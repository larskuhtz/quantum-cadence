/-
Where the guide's quotations come from: the source files of the development,
read while a chapter elaborates, and the links to them on GitHub.

Nothing here is rendered. The elements ([Decl.lean](Decl.lean),
[Model.lean](Model.lean)) use it to find

* a declaration's source text, from its declaration range, and the end of its
  *statement* (`statementEnd`, a scanner: the rules are at the function);
* one Veil command of a model file by its header (`findCommand`);
* the GitHub address of a file and a line range (`blobUrl`), at the revision
  named by the environment variable `GUIDE_REF` (default `master`).

The files are read relative to the project root, where lake elaborates the
guide. Lake does not track them, so [guide.sh](../../../scripts/guide.sh)
forces the chapters to re-elaborate on every run.
-/
import VersoManual

open Lean
open SubVerso.Highlighting

namespace QuantumCadenceGuide

/-! ## GitHub -/

def repoUrl : String := "https://github.com/larskuhtz/quantum-cadence"

/-- The revision the guide links to: `GUIDE_REF`, else `master`. -/
def guideRef : IO String := do
  let r := ((← IO.getEnv "GUIDE_REF").getD "").toList.filter (!·.isWhitespace)
  return if r.isEmpty then "master" else String.ofList r

/-- `path` (relative to the repository root) on GitHub, with an optional line
range. -/
def blobUrl (ref path : String) (lines : Option (Nat × Nat) := none) : String :=
  s!"{repoUrl}/blob/{ref}/{path}" ++ match lines with
    | some (a, b) => if a == b then s!"#L{a}" else s!"#L{a}-L{b}"
    | none => ""

/-- Where lake checks Veil out. The statements of the development use Veil's
own definitions (its quorum class, its transition systems and their reachable
states), so `{defn}` may quote those too: read from this checkout, and linked
to Veil's repository at the revision the manifest pins. -/
def veilCheckout : String := ".lake/packages/veil"

/-- Veil's repository address and its pinned revision, from
`lake-manifest.json`. -/
def veilPin : IO (String × String) := do
  let .ok j := Json.parse (← IO.FS.readFile "lake-manifest.json")
    | throw <| IO.userError "lake-manifest.json is not JSON"
  let .ok pkgs := j.getObjValAs? (Array Json) "packages"
    | throw <| IO.userError "lake-manifest.json has no package list"
  for p in pkgs do
    match p.getObjValAs? String "name", p.getObjValAs? String "url", p.getObjValAs? String "rev" with
    | .ok "veil", .ok url, .ok rev => return (url, rev)
    | _, _, _ => pure ()
  throw <| IO.userError "lake-manifest.json pins no package named veil"

/-- `file, lines a–b` as link text. -/
def rangeText (file : String) (a b : Nat) : String :=
  if a == b then s!"{file}, line {a}" else s!"{file}, lines {a}–{b}"

def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

/-- `path` with `.` and `..` segments resolved; `none` if it leaves the root. -/
def normalizePath (path : String) : Option String := do
  let mut out : Array String := #[]
  for seg in path.splitOn "/" do
    if seg == "" || seg == "." then continue
    if seg == ".." then
      if out.isEmpty then failure
      out := out.pop
    else out := out.push seg
  return "/".intercalate out.toList

/-- The directory part of a repository path, with a trailing slash. -/
def dirOf (path : String) : String :=
  match (path.splitOn "/").dropLast with
  | [] => ""
  | ds => "/".intercalate ds ++ "/"

/-- Markdown written in `file` with the target of every relative link
rewritten to its GitHub address, so that a docstring's links work in the guide
as they do on GitHub. Links with a scheme and bare fragments are kept. -/
def rewriteRelativeLinks (ref file md : String) : String := Id.run do
  let cs := md.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == ']' && i + 1 < cs.size && cs[i+1]! == '(' then
      let mut j := i + 2
      while j < cs.size && cs[j]! != ')' && !cs[j]!.isWhitespace do j := j + 1
      let target := String.ofList (cs.extract (i + 2) j).toList
      let (path, frag) := match target.splitOn "#" with
        | p :: rest => (p, if rest.isEmpty then "" else "#" ++ "#".intercalate rest)
        | [] => (target, "")
      let isRelative := !path.isEmpty && !(path.toList.contains ':') && !path.startsWith "/"
      match isRelative, normalizePath (dirOf file ++ path) with
      | true, some p =>
        out := out ++ "](".toList.toArray ++ (blobUrl ref p ++ frag).toList.toArray
        i := j
      | _, _ =>
        out := out.push cs[i]!
        i := i + 1
    else
      out := out.push cs[i]!
      i := i + 1
  return String.ofList out.toList

/-! ## Declarations and their files -/

/-- The module a declaration was introduced in. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- The source file of a module, relative to the project root. -/
def moduleFile (m : Name) : String :=
  "/".intercalate (m.components.map toString) ++ ".lean"

/-- A source file, as characters, with the offset of each line's start. -/
structure SourceFile where
  path : String
  chars : Array Char
  /-- `lineStarts[k]` is the offset of line `k + 1`. -/
  lineStarts : Array Nat

def SourceFile.load (path : String) : IO SourceFile := do
  let fp : System.FilePath := path
  unless ← fp.pathExists do
    throw <| IO.userError s!"{path} does not exist"
  let chars := (← IO.FS.readFile fp).toList.toArray
  let mut starts := #[0]
  for i in [0:chars.size] do
    if chars[i]! == '\n' then starts := starts.push (i + 1)
  return { path, chars, lineStarts := starts }

/-- The offset of a (1-based line, codepoint column) position. -/
def SourceFile.offset (f : SourceFile) (p : Position) : Nat :=
  f.lineStarts[p.line - 1]?.getD f.chars.size + p.column

/-- The 1-based line of an offset. -/
def SourceFile.lineOf (f : SourceFile) (off : Nat) : Nat := Id.run do
  let mut l := 0
  for s in f.lineStarts do
    if s ≤ off then l := l + 1 else break
  return l

def SourceFile.text (f : SourceFile) (a b : Nat) : String :=
  String.ofList (f.chars.extract a b).toList

/-! ## The scanner -/

def isIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || isLetterLike c ||
    isSubScriptAlnum c

def isOpen (c : Char) : Bool := "([{⟨⦃⟦⁅".toList.contains c
def isClose (c : Char) : Bool := ")]}⟩⦄⟧⁆".toList.contains c

/-- Does `s` occur at offset `i`? -/
def at? (cs : Array Char) (i : Nat) (s : String) : Bool :=
  (s.toList.zipIdx).all fun (c, k) => cs[i + k]? == some c

/-- If a comment, string or `«…»` name starts at `i`, the offset just after
it. Block comments nest. -/
def skipOpaque (cs : Array Char) (i : Nat) : Option Nat := Id.run do
  if at? cs i "--" then
    let mut j := i
    while j < cs.size && cs[j]! != '\n' do j := j + 1
    return some j
  if at? cs i "/-" then
    let mut j := i + 2
    let mut depth := 1
    while j < cs.size && depth > 0 do
      if at? cs j "/-" then depth := depth + 1; j := j + 2
      else if at? cs j "-/" then depth := depth - 1; j := j + 2
      else j := j + 1
    return some j
  if cs[i]? == some '"' then
    let mut j := i + 1
    while j < cs.size && cs[j]! != '"' do
      j := j + (if cs[j]! == '\\' then 2 else 1)
    return some (j + 1)
  if cs[i]? == some '«' then
    let mut j := i + 1
    while j < cs.size && cs[j]! != '»' do j := j + 1
    return some (j + 1)
  return none

/-- The word (identifier characters) starting at `i`, if `i` starts one. -/
def wordAt (cs : Array Char) (i : Nat) : String := Id.run do
  if i > 0 && isIdChar cs[i-1]! then return ""
  let mut j := i
  while j < cs.size && (isIdChar cs[j]! || (cs[j]! == '.' && j > i)) do j := j + 1
  return String.ofList (cs.extract i j).toList

def declKeywords : List String :=
  ["theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
   "opaque", "axiom"]

def declModifiers : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "public"]

/-- Where the declaration starting at `start` (its declaration range) begins
once its doc comment is skipped: the offset of its first attribute, modifier
or keyword, and the keyword. Fails unless the text is doc comment,
attributes, modifiers, keyword. -/
def declHead (f : SourceFile) (start stop : Nat) : Except String (Nat × Nat × String) := do
  let cs := f.chars
  let ws (i : Nat) : Nat := Id.run do
    let mut j := i
    while j < stop && cs[j]!.isWhitespace do j := j + 1
    return j
  let mut i := ws start
  if at? cs i "/--" then
    i := ws ((skipOpaque cs i).getD stop)
  let head := i
  let mut fuel := 64
  while fuel > 0 do
    fuel := fuel - 1
    if at? cs i "@[" then
      let mut j := i + 2
      let mut depth := 1
      while j < stop && depth > 0 do
        if cs[j]! == '[' then depth := depth + 1
        else if cs[j]! == ']' then depth := depth - 1
        j := j + 1
      i := ws j
      continue
    let w := wordAt cs i
    if declModifiers.contains w then
      i := ws (i + w.length)
      continue
    if declKeywords.contains w then
      return (head, i, w)
    let found := String.ofList ((cs.extract i (min stop (i + 40))).toList.takeWhile (· != '\n'))
    throw s!"{f.path}:{f.lineOf i}: expected a declaration keyword ({", ".intercalate declKeywords}) \
      after the doc comment, attributes and modifiers, found `{found}`; a declaration that a \
      command generates has no source text of its own (name it with {"{"}decl} instead)"
  throw s!"{f.path}:{f.lineOf i}: could not find the declaration keyword"

/-- The end of a declaration's statement: the offset of the token that starts
its body. Scanning from `from` (after the keyword) to `stop` (the end of the
declaration range), skipping comments, strings and `«…»` names, and counting
brackets `( [ { ⟨ ⦃ ⟦ ⁅`, the statement ends at the first of these at bracket
depth 0:

* `:=`, unless it belongs to a `let` or `have` in the statement (each `let`
  or `have` at depth 0 claims the next `:=`);
* the keyword `where` (an instance or structure-valued definition);
* a `|` that starts a line, unless it continues a `match` or `fun` of the
  statement, or is `||` or `|>` (a definition by pattern matching).

If none is found before `stop` the boundary is unknown, which is an error. -/
def statementEnd (f : SourceFile) (from_ stop : Nat) : Except String Nat := do
  let cs := f.chars
  let mut i := from_
  let mut depth : Nat := 0
  let mut pendingDefs : Nat := 0
  let mut inMatch := false
  let mut lineStart := true
  while i < stop do
    if let some j := skipOpaque cs i then
      i := j
      continue
    let c := cs[i]!
    if c == '\n' then
      lineStart := true; i := i + 1; continue
    if c.isWhitespace then
      i := i + 1; continue
    let wasLineStart := lineStart
    lineStart := false
    if isOpen c then
      depth := depth + 1; i := i + 1; continue
    if isClose c then
      if depth == 0 then
        throw s!"{f.path}:{f.lineOf i}: unbalanced `{c}` in the statement"
      depth := depth - 1; i := i + 1; continue
    if depth == 0 then
      if at? cs i ":=" then
        if pendingDefs > 0 then
          pendingDefs := pendingDefs - 1; i := i + 2; continue
        return i
      if c == '|' && wasLineStart && !inMatch && !at? cs i "||" && !at? cs i "|>" then
        return i
      let w := wordAt cs i
      if w == "where" then return i
      if w == "let" || w == "have" then pendingDefs := pendingDefs + 1
      if w == "match" || w == "fun" || w == "λ" then inMatch := true
      if !w.isEmpty then
        i := i + w.length; continue
    i := i + 1
  throw s!"{f.path}:{f.lineOf from_}: cannot find where the statement ends (no `:=`, `where` \
    or line-initial `|` at bracket depth 0 before the end of the declaration)"

/-- A declaration's source, located. -/
structure DeclText where
  file : String
  /-- For a declaration of Veil: the address of `file` in Veil's repository at
  the pinned revision. `none` for a declaration of the development. -/
  external : Option String := none
  /-- The 1-based lines of the whole declaration range, doc comment included. -/
  startLine : Nat
  endLine : Nat
  /-- From the first attribute, modifier or keyword to the end of the range. -/
  whole : String
  /-- From the first attribute, modifier or keyword to the start of the body,
  or why that boundary could not be found. -/
  statement : Except String String
  keyword : String

/-- `text` with the indentation its first line had in the file restored, and
trailing blanks removed. -/
def withIndent (f : SourceFile) (off : Nat) (text : String) : String :=
  let ls := f.lineStarts[f.lineOf off - 1]?.getD off
  let pre := f.chars.extract ls off
  let indent := if pre.all (· == ' ') then String.ofList pre.toList else ""
  let body := (text.toList.reverse.dropWhile Char.isWhitespace).reverse
  indent ++ String.ofList body

/-- The source text of the declaration `n`, from its declaration range. -/
def declText (n : Name) : CoreM DeclText := do
  let env ← getEnv
  let some m := moduleOf env n
    | throwError "{n} is not declared in an imported module"
  let own := (`QuantumCadence).isPrefixOf m
  unless own || (`Veil).isPrefixOf m do
    throwError "{n} is declared in {m}, outside this development and Veil; the guide quotes \
      only their sources"
  let some ranges ← findDeclarationRanges? n
    | throwError "{n} has no declaration range; it was generated, not written in {moduleFile m}"
  let path := moduleFile m
  let external ← if own then pure none else do
    let (url, rev) ← veilPin
    pure (some s!"{url}/blob/{rev}/{path}")
  let f ← SourceFile.load (if own then path else s!"{veilCheckout}/{path}")
  let a := f.offset ranges.range.pos
  let b := f.offset ranges.range.endPos
  let (head, kw, keyword) ← match declHead f a b with
    | .ok r => pure r
    | .error e => throwError e
  let statement := (statementEnd f (kw + keyword.length) b).map
    fun e => withIndent f head (f.text head e)
  return { file := path, external,
           startLine := ranges.range.pos.line, endLine := ranges.range.endPos.line,
           whole := withIndent f head (f.text head b),
           statement, keyword }

/-! ## Veil commands of a model file -/

/-- One command of a model file. -/
structure Command where
  /-- The text of the `/-- … -/` comment directly in front, delimiters removed. -/
  doc : Option String
  /-- 1-based lines: the doc comment's first (or the header's), the header's,
  the command's last. -/
  docLine : Nat
  headerLine : Nat
  endLine : Nat
  code : String

/-- For each line, whether it begins inside a block comment. -/
def commentedLines (f : SourceFile) : Array Bool := Id.run do
  let cs := f.chars
  let mut out := #[]
  let mut depth : Nat := 0
  let mut i := 0
  let mut line := 0
  out := out.push false
  while i < cs.size do
    if depth == 0 && at? cs i "--" then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
      continue
    if depth == 0 && cs[i]! == '"' then
      i := (skipOpaque cs i).getD cs.size
      continue
    if at? cs i "/-" then depth := depth + 1; i := i + 2; continue
    if depth > 0 && at? cs i "-/" then depth := depth - 1; i := i + 2; continue
    if cs[i]! == '\n' then
      line := line + 1
      out := out.push (depth > 0)
    i := i + 1
  return out

def lineText (f : SourceFile) (l : Nat) : String :=
  let a := f.lineStarts[l - 1]?.getD f.chars.size
  let b := (f.lineStarts[l]?.map (· - 1)).getD f.chars.size
  f.text a b

def isBlank (s : String) : Bool := s.toList.all Char.isWhitespace

/-- The 1-based lines of the file that start a command with `header`: the line
begins (column 0, outside comments) with `header`, followed by the end of the
line or a character that cannot continue a name. -/
def headerLines (f : SourceFile) (header : String) : Array Nat := Id.run do
  let commented := commentedLines f
  let mut out := #[]
  for l in [1:f.lineStarts.size + 1] do
    if commented[l - 1]?.getD false then continue
    let t := lineText f l
    if !t.startsWith header then continue
    match t.toList.drop header.length with
    | [] => out := out.push l
    | c :: _ => if !isIdChar c then out := out.push l
  return out

/-- The doc comment directly in front of line `l`: its first line and text. -/
def docBefore (f : SourceFile) (l : Nat) : Option (Nat × String) := Id.run do
  if l ≤ 1 then return none
  let prev := (lineText f (l - 1)).toList.reverse.dropWhile Char.isWhitespace
  unless prev.take 2 == ['/', '-'] do return none
  -- walk up to the line that opens it
  let mut k := l - 1
  while k ≥ 1 do
    let t := lineText f k
    if t.startsWith "/--" then break
    if t.startsWith "/-" || isBlank t then return none
    k := k - 1
  if k == 0 then return none
  let a := f.lineStarts[k - 1]!
  let b := (f.lineStarts[l - 1]!) - 1
  let raw := (f.text a b).toList
  let inner := ((raw.drop 3).reverse.dropWhile Char.isWhitespace).reverse
  let inner := (inner.reverse.drop 2).reverse
  -- remove the common indentation of continuation lines
  let lines := (String.ofList inner).splitOn "\n"
  let indentOf (s : String) := (s.toList.takeWhile (· == ' ')).length
  let rest := (lines.drop 1).filter (!isBlank ·)
  let common := rest.foldl (fun m s => min m (indentOf s)) 1000
  let first := String.ofList ((lines.headD "").toList.dropWhile (· == ' '))
  let body := first :: (lines.drop 1).map (fun s => String.ofList (s.toList.drop common))
  return some (k, "\n".intercalate body)

/-- The last line of the command whose header is on line `l`. If the first
`{` at bracket depth 0 ends its line, the command is brace-delimited and runs
to the matching `}`; otherwise it runs to the line before the next blank line
or the next line that starts in column 0. -/
def commandEnd (f : SourceFile) (l : Nat) : Except String Nat := do
  let cs := f.chars
  let lastLine := f.lineStarts.size
  -- paragraph end
  let mut para := l
  while para + 1 ≤ lastLine do
    let t := lineText f (para + 1)
    if isBlank t || !(t.toList.headD ' ').isWhitespace then break
    para := para + 1
  -- a body brace in the paragraph?
  let stop := (f.lineStarts[para]?.getD cs.size)
  let mut i := f.lineStarts[l - 1]!
  let mut depth : Nat := 0
  while i < stop do
    if let some j := skipOpaque cs i then
      i := j; continue
    let c := cs[i]!
    if c == '{' && depth == 0 then
      -- does it end its line?
      let mut j := i + 1
      let mut endsLine := true
      while j < cs.size && cs[j]! != '\n' do
        if at? cs j "--" then break
        if !cs[j]!.isWhitespace then endsLine := false; break
        j := j + 1
      if endsLine then
        -- brace mode: find the matching close
        let mut k := i + 1
        let mut d : Nat := 1
        while k < cs.size && d > 0 do
          if let some k' := skipOpaque cs k then
            k := k'; continue
          if cs[k]! == '{' then d := d + 1
          else if cs[k]! == '}' then d := d - 1
          k := k + 1
        if d > 0 then
          throw s!"{f.path}:{l}: the `{"{"}` that opens the command has no matching `}`"
        return f.lineOf (k - 1)
    if isOpen c then depth := depth + 1
    else if isClose c && depth > 0 then depth := depth - 1
    i := i + 1
  return para

/-- The one command of the file whose header line begins with `header`. -/
def findCommand (f : SourceFile) (header : String) : Except String Command := do
  let hits := headerLines f header
  let #[l] := hits
    | if hits.isEmpty then
        throw s!"no line of {f.path} begins with `{header}` (in column 0, outside comments, \
          followed by a character that cannot continue a name)"
      else
        throw s!"{hits.size} lines of {f.path} begin with `{header}` (lines \
          {", ".intercalate (hits.toList.map toString)}); make the header longer so that \
          it matches one"
  let e ← commandEnd f l
  let doc := docBefore f l
  let a := f.lineStarts[l - 1]!
  let b := (f.lineStarts[e]?.map (· - 1)).getD f.chars.size
  return { doc := doc.map (·.2), docLine := (doc.map (·.1)).getD l, headerLine := l, endLine := e,
           code := f.text a b }

/-! ## Highlighting without elaboration

The quoted text is not elaborated (a model command would need its module's
state), so it is highlighted lexically: keywords, comments, doc comments,
string and number literals. Everything else is plain text. -/

def keywords : List String :=
  declKeywords ++ declModifiers ++
  ["where", "extends", "fun", "let", "have", "show", "from", "by", "at", "with", "match",
   "if", "then", "else", "do", "return", "forall", "exists", "Type", "Prop", "Sort",
   "deriving", "omit", "in", "open", "namespace", "section", "end", "variable",
   "action", "safety", "invariant", "relation", "individual", "function", "immutable",
   "after_init", "instantiate", "type", "require", "ghost", "assumption", "procedure",
   "assert", "assume", "step_property", "pure"]

def symbolKeywords : List Char := ['∀', '∃', 'λ']

/-- `code` as lexically highlighted Lean. -/
def highlightLexically (code : String) : Highlighted := Id.run do
  let cs := code.toList.toArray
  let mut out : Array Highlighted := #[]
  let mut text : Array Char := #[]
  let mut i := 0
  let flush (out : Array Highlighted) (text : Array Char) : Array Highlighted :=
    if text.isEmpty then out else out.push (.text (String.ofList text.toList))
  while i < cs.size do
    let tok? : Option (Token.Kind × Nat) :=
      if at? cs i "/--" then (skipOpaque cs i).map fun j => (Token.Kind.docComment, j)
      else if at? cs i "--" || at? cs i "/-" then
        (skipOpaque cs i).map fun j =>
          ((if at? cs i "--" then Token.Kind.lineComment else Token.Kind.blockComment), j)
      else if cs[i]! == '"' then (skipOpaque cs i).map fun j => (Token.Kind.str none false, j)
      else if cs[i]!.isDigit && (i == 0 || !isIdChar cs[i-1]!) then
        let j := Id.run do
          let mut j := i
          while j < cs.size && cs[j]!.isDigit do j := j + 1
          return j
        some (Token.Kind.num none none, j)
      else if symbolKeywords.contains cs[i]! then some (Token.Kind.keyword none none none, i + 1)
      else
        let w := wordAt cs i
        if !w.isEmpty && keywords.contains w then some (Token.Kind.keyword none none none, i + w.length)
        else none
    match tok? with
    | some (k, j) =>
      out := flush out text
      text := #[]
      out := out.push (.token ⟨k, String.ofList (cs.extract i j).toList⟩)
      i := j
    | none =>
      let w := wordAt cs i
      if !w.isEmpty then
        text := text ++ w.toList.toArray
        i := i + w.length
      else
        text := text.push cs[i]!
        i := i + 1
  return .seq (flush out text)

end QuantumCadenceGuide
