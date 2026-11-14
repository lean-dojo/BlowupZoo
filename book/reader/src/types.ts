// Shape of public/data/site.json, produced by scripts/build-data.mjs from data/nodes.json
// and the Markdown under content/.

export type SiteNode = {
  id: string;
  name: string;
  kind: string;
  phase: string;
  title: string;
  module: string;
  file: string;
  line: number;
  endLine: number;
  // GitHub link at source.revision. Exact (with a #L..-L.. fragment) when the committed text at
  // those lines is the excerpt; without the fragment when the file exists at the revision but
  // these lines changed in the working tree; empty when the file is not in the repository at the
  // revision at all. See tooling/export_atlas.py.
  url: string;
  statement: string;
  docstring: string;
  axioms: string[];
  dependencies: string[];
  leanSource: string;
  // True when the file differs from the recorded revision (uncommitted work): the excerpt and
  // line numbers are the working tree's. Whether the URL can be trusted is encoded in `url`.
  dirty: boolean;
  // Added by the build step.
  dependents: string[];
  chapters: string[];
  statementLines: string[];
  sourceLines: string[];
  docstringHtml: string;
};

export type SitePhase = {
  id: string;
  title: string;
  // The part of the book (content/parts.json) the phase belongs to.
  part: string;
};

export type SitePart = { id: string; label: string };

export type TocEntry = { level: number; id: string; text: string };

// A searchable block of chapter text (a paragraph, list item or table). `anchor` is the id to
// scroll to: the details block holding the passage (`hidden`), else the nearest heading, else
// empty for text before the first heading. `section` is that heading's or block's title.
export type Passage = { anchor: string; section: string; text: string; hidden: boolean };

export type SiteModule = {
  id: string;
  file: string;
  group: string;
  // The part of the book whose proof the module's library carries.
  part: string;
  dependencies: string[];
  metaDependencies: string[];
};

export type Chapter = {
  number: string;
  part: { id: string; label: string };
  slug: string;
  title: string;
  summary: string;
  file: string;
  html: string;
  toc: TocEntry[];
  passages: Passage[];
  mentions: string[];
};

export type Reference = {
  key: string;
  authors: string;
  title: string;
  venue: string;
  year: string;
  url: string;
};

export type SiteData = {
  generatedAt: string;
  source: {
    repository: string;
    revision: string;
    branch?: string;
    // Number of library files that differ from `revision` when the data was exported, and the
    // SHA-256 of `git diff --binary HEAD` at that time (present only when dirtyFiles > 0).
    dirtyFiles?: number;
    worktree?: string;
  };
  origin: { nodes: string; chapters: string };
  phases: SitePhase[];
  parts: SitePart[];
  nodes: SiteNode[];
  modules: SiteModule[];
  chapters: Chapter[];
  landing: { lede?: string; authors?: string[]; html: string };
  references: Reference[];
};
