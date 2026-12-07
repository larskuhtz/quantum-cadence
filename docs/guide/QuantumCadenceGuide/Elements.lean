/-
Everything a chapter of the guide needs, in one import: the elements, and the
development they talk about.

A chapter resolves its references (`{decl}`, `{claim}`, `{defn}`) in its own
environment, so the development is imported here, once. The elements, by
module:

* [Decl.lean](Decl.lean) — `{decl}`, `{claim}`, `{defn}`, `{src}`;
* [Model.lean](Model.lean) — `{model}`, Veil commands quoted by header, and
  `{explorer}`, a link into the model explorer;
* [Cite.lean](Cite.lean) — `{cite}`, a paper citation from the label map;
* [ClaimsBox.lean](ClaimsBox.lean) — `:::claims`, a set-off box;
* [ChapterList.lean](ChapterList.lean) — `{chapterList}` and `{chapter X}`.

[Source.lean](Source.lean) reads the source files and builds the GitHub
links; [Blocks.lean](Blocks.lean) holds the shared presentation. An edit to
any of these rebuilds every chapter.
-/
import QuantumCadenceGuide.Decl
import QuantumCadenceGuide.Model
import QuantumCadenceGuide.Cite
import QuantumCadenceGuide.ClaimsBox
import QuantumCadenceGuide.ChapterList
import QuantumCadence
