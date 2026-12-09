/-
  Kepler.Text.LP.M25.Trees — 462 face-only multi-terminal graph split
  trees (lane `hlp-m25-faceonly-w1`, 2026-12-10).

  Generated from the archive `.dat` `root_case` (HOL `lp_certificate_case`):
  each split node carries its HOL split type + `split_face` vertex list;
  each terminal leaf carries precision + `infeasible` flag.  DFS terminal
  order (`LpCaseTree.dfsTerminals`) is the archive record order `t%04d`.

  No axiom / sorry / admit / native_decide.
-/
import Kepler.Text.LP.LPSchema

set_option maxRecDepth 1000000

namespace Kepler.Text.LP.M25.Trees

open Kepler.Text.LP

/-- `229367313231` (`easy_1.dat` #0): 13 terminals, 0 infeasible. -/
def t229367313231 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [11, 7, 5, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `46026013883` (`easy_1.dat` #2): 5 terminals, 0 infeasible. -/
def t46026013883 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `199733572812` (`easy_1.dat` #68): 25 terminals, 0 infeasible. -/
def t199733572812 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `181537581203` (`easy_1.dat` #71): 9 terminals, 0 infeasible. -/
def t181537581203 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ]
    ]

/-- `86369567240` (`easy_1.dat` #84): 5 terminals, 0 infeasible. -/
def t86369567240 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `213347386471` (`easy_1.dat` #92): 9 terminals, 0 infeasible. -/
def t213347386471 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `178295012702` (`easy_1.dat` #95): 5 terminals, 0 infeasible. -/
def t178295012702 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `197221015797` (`easy_1.dat` #99): 13 terminals, 0 infeasible. -/
def t197221015797 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [4, 3, 6, 7]⟩
        [ 
          .split ⟨.quad, [1, 0, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `233072019024` (`easy_1.dat` #101): 25 terminals, 0 infeasible. -/
def t233072019024 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [6, 7, 8, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `94647732523` (`easy_1.dat` #107): 37 terminals, 0 infeasible. -/
def t94647732523 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [8, 1, 7, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p5, false, [], [], []⟩,
          .split ⟨.quad, [8, 1, 7, 10]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [8, 1, 7, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [8, 1, 7, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `238019115164` (`easy_1.dat` #114): 5 terminals, 0 infeasible. -/
def t238019115164 : LpCaseTree :=
  .split ⟨.quad, [12, 6, 9, 10]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `62672478742` (`easy_1.dat` #130): 5 terminals, 0 infeasible. -/
def t62672478742 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `57874684911` (`easy_1.dat` #141): 21 terminals, 0 infeasible. -/
def t57874684911 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `51378360149` (`easy_1.dat` #146): 5 terminals, 0 infeasible. -/
def t51378360149 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `36621172094` (`easy_1.dat` #157): 5 terminals, 0 infeasible. -/
def t36621172094 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `214859643337` (`easy_1.dat` #164): 5 terminals, 0 infeasible. -/
def t214859643337 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `245046698600` (`easy_1.dat` #167): 29 terminals, 0 infeasible. -/
def t245046698600 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [9, 0, 4, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ]
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `167303348603` (`easy_1.dat` #168): 9 terminals, 0 infeasible. -/
def t167303348603 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `232587358497` (`easy_1.dat` #172): 5 terminals, 0 infeasible. -/
def t232587358497 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `44420845129` (`easy_1.dat` #205): 5 terminals, 0 infeasible. -/
def t44420845129 : LpCaseTree :=
  .split ⟨.quad, [4, 3, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `100872450991` (`easy_1.dat` #206): 49 terminals, 0 infeasible. -/
def t100872450991 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `249851725458` (`easy_1.dat` #209): 5 terminals, 0 infeasible. -/
def t249851725458 : LpCaseTree :=
  .split ⟨.quad, [4, 3, 6, 7]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `10477128631` (`easy_1.dat` #211): 5 terminals, 0 infeasible. -/
def t10477128631 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `67080561369` (`easy_1.dat` #214): 5 terminals, 0 infeasible. -/
def t67080561369 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `212518403727` (`easy_1.dat` #215): 5 terminals, 0 infeasible. -/
def t212518403727 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `151513077997` (`easy_1.dat` #216): 5 terminals, 0 infeasible. -/
def t151513077997 : LpCaseTree :=
  .split ⟨.quad, [4, 3, 2, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `120808430889` (`easy_1.dat` #223): 13 terminals, 0 infeasible. -/
def t120808430889 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `85480334995` (`easy_1.dat` #234): 29 terminals, 0 infeasible. -/
def t85480334995 : LpCaseTree :=
  .split ⟨.quad, [6, 2, 7, 8]⟩
    [ 
      .split ⟨.quad, [9, 0, 5, 10]⟩
        [ 
          .split ⟨.quad, [0, 1, 2, 3]⟩
            [ 
              .split ⟨.quad, [0, 3, 4, 5]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .split ⟨.quad, [0, 3, 4, 5]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .split ⟨.quad, [0, 3, 4, 5]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .split ⟨.quad, [0, 3, 4, 5]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `142655941184` (`easy_1.dat` #239): 5 terminals, 0 infeasible. -/
def t142655941184 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `90297313372` (`easy_1.dat` #240): 5 terminals, 0 infeasible. -/
def t90297313372 : LpCaseTree :=
  .split ⟨.quad, [4, 3, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `53589559927` (`easy_1.dat` #259): 21 terminals, 0 infeasible. -/
def t53589559927 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `145411049077` (`easy_1.dat` #291): 5 terminals, 0 infeasible. -/
def t145411049077 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `180896555538` (`easy_1.dat` #292): 21 terminals, 0 infeasible. -/
def t180896555538 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `92865666145` (`easy_1.dat` #306): 9 terminals, 0 infeasible. -/
def t92865666145 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [9, 4, 10, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `152319053093` (`easy_1.dat` #311): 5 terminals, 0 infeasible. -/
def t152319053093 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `251818921426` (`easy_1.dat` #316): 9 terminals, 0 infeasible. -/
def t251818921426 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `146445562730` (`easy_1.dat` #317): 9 terminals, 0 infeasible. -/
def t146445562730 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `108947910402` (`easy_1.dat` #319): 5 terminals, 0 infeasible. -/
def t108947910402 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `105156525934` (`easy_1.dat` #328): 5 terminals, 0 infeasible. -/
def t105156525934 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `111586841555` (`easy_1.dat` #340): 49 terminals, 0 infeasible. -/
def t111586841555 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [11, 6, 8, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p6, false, [], [], []⟩
    ]

/-- `17829919176` (`easy_1.dat` #349): 5 terminals, 0 infeasible. -/
def t17829919176 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `29383777015` (`easy_1.dat` #361): 5 terminals, 0 infeasible. -/
def t29383777015 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `62728797023` (`easy_1.dat` #363): 9 terminals, 0 infeasible. -/
def t62728797023 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `77163246273` (`easy_1.dat` #381): 5 terminals, 0 infeasible. -/
def t77163246273 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `74389574015` (`easy_1.dat` #382): 17 terminals, 0 infeasible. -/
def t74389574015 : LpCaseTree :=
  .split ⟨.quad, [4, 3, 2, 6]⟩
    [ 
      .split ⟨.quad, [1, 0, 8, 9]⟩
        [ 
          .split ⟨.quad, [8, 5, 10, 12]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .split ⟨.quad, [0, 1, 2, 3]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `222443277122` (`easy_1.dat` #389): 5 terminals, 0 infeasible. -/
def t222443277122 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `234511714565` (`easy_1.dat` #392): 5 terminals, 1 infeasible. -/
def t234511714565 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `247295606871` (`easy_1.dat` #393): 5 terminals, 0 infeasible. -/
def t247295606871 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `223930428697` (`easy_1.dat` #394): 5 terminals, 0 infeasible. -/
def t223930428697 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `92991475035` (`easy_1.dat` #396): 21 terminals, 0 infeasible. -/
def t92991475035 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `241602698874` (`easy_1.dat` #398): 9 terminals, 0 infeasible. -/
def t241602698874 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [9, 8, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `79927135476` (`easy_1.dat` #408): 25 terminals, 0 infeasible. -/
def t79927135476 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [5, 2, 6, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 2, 6, 7]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 2, 6, 7]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 2, 6, 7]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 2, 6, 7]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `125666511797` (`easy_1.dat` #414): 5 terminals, 0 infeasible. -/
def t125666511797 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `21943083135` (`easy_1.dat` #415): 5 terminals, 0 infeasible. -/
def t21943083135 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `233312933979` (`easy_10.dat` #0): 5 terminals, 0 infeasible. -/
def t233312933979 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `42914567770` (`easy_10.dat` #149): 5 terminals, 0 infeasible. -/
def t42914567770 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `153129252928` (`easy_10.dat` #161): 5 terminals, 0 infeasible. -/
def t153129252928 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `68126966034` (`easy_10.dat` #242): 5 terminals, 0 infeasible. -/
def t68126966034 : LpCaseTree :=
  .split ⟨.quad, [7, 3, 9, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `197948745319` (`easy_10.dat` #245): 5 terminals, 0 infeasible. -/
def t197948745319 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `149036738197` (`easy_10.dat` #377): 25 terminals, 0 infeasible. -/
def t149036738197 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 9]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `44952706223` (`easy_10.dat` #402): 15 terminals, 0 infeasible. -/
def t44952706223 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 8]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `142282162558` (`easy_10.dat` #451): 5 terminals, 0 infeasible. -/
def t142282162558 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p6, false, [], [], []⟩
    ]

/-- `225248006752` (`easy_10.dat` #539): 5 terminals, 0 infeasible. -/
def t225248006752 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `204094963109` (`easy_10.dat` #607): 5 terminals, 0 infeasible. -/
def t204094963109 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `26494148998` (`easy_10.dat` #616): 9 terminals, 0 infeasible. -/
def t26494148998 : LpCaseTree :=
  .split ⟨.quad, [11, 0, 5, 12]⟩
    [ 
      .split ⟨.quad, [7, 6, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `153662214806` (`easy_10.dat` #690): 9 terminals, 0 infeasible. -/
def t153662214806 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.quad, [9, 3, 2, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `95136066519` (`easy_10.dat` #714): 13 terminals, 0 infeasible. -/
def t95136066519 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 7]⟩
    [ 
      .split ⟨.quad, [1, 0, 6, 9]⟩
        [ 
          .split ⟨.quad, [0, 4, 5, 6]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `204675168024` (`easy_10.dat` #845): 9 terminals, 0 infeasible. -/
def t204675168024 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 7, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `11078540113` (`easy_10.dat` #884): 9 terminals, 0 infeasible. -/
def t11078540113 : LpCaseTree :=
  .split ⟨.quad, [7, 0, 6, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 6, 9, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `200518010919` (`easy_11.dat` #53): 5 terminals, 0 infeasible. -/
def t200518010919 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `167319765423` (`easy_11.dat` #154): 5 terminals, 0 infeasible. -/
def t167319765423 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `213323591175` (`easy_11.dat` #194): 5 terminals, 0 infeasible. -/
def t213323591175 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `226586736615` (`easy_11.dat` #253): 5 terminals, 0 infeasible. -/
def t226586736615 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `129049243019` (`easy_11.dat` #321): 9 terminals, 0 infeasible. -/
def t129049243019 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [6, 5, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `157383450592` (`easy_11.dat` #333): 21 terminals, 0 infeasible. -/
def t157383450592 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [5, 3, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 3, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 3, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [5, 3, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `14777252572` (`easy_11.dat` #349): 21 terminals, 0 infeasible. -/
def t14777252572 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .split ⟨.quad, [9, 10, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 10, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 10, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 10, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `169780381606` (`easy_11.dat` #359): 15 terminals, 0 infeasible. -/
def t169780381606 : LpCaseTree :=
  .split ⟨.quad, [9, 3, 2, 10]⟩
    [ 
      .split ⟨.pent, [0, 4, 5, 6, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `50329387098` (`easy_11.dat` #486): 25 terminals, 6 infeasible. -/
def t50329387098 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `116921636014` (`easy_11.dat` #498): 5 terminals, 0 infeasible. -/
def t116921636014 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `43362603887` (`easy_11.dat` #534): 9 terminals, 0 infeasible. -/
def t43362603887 : LpCaseTree :=
  .split ⟨.quad, [11, 0, 5, 12]⟩
    [ 
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `224222535931` (`easy_11.dat` #539): 5 terminals, 0 infeasible. -/
def t224222535931 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `228609753490` (`easy_11.dat` #546): 5 terminals, 0 infeasible. -/
def t228609753490 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `117491489162` (`easy_11.dat` #720): 5 terminals, 0 infeasible. -/
def t117491489162 : LpCaseTree :=
  .split ⟨.quad, [8, 0, 6, 9]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `150404678030` (`easy_12.dat` #229): 9 terminals, 0 infeasible. -/
def t150404678030 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 7, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `99747768328` (`easy_12.dat` #277): 9 terminals, 0 infeasible. -/
def t99747768328 : LpCaseTree :=
  .split ⟨.quad, [9, 0, 5, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [11, 6, 7, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `66478346114` (`easy_12.dat` #355): 5 terminals, 0 infeasible. -/
def t66478346114 : LpCaseTree :=
  .split ⟨.quad, [10, 1, 8, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `3334037814` (`easy_12.dat` #415): 5 terminals, 0 infeasible. -/
def t3334037814 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `33029157920` (`easy_12.dat` #431): 5 terminals, 0 infeasible. -/
def t33029157920 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 7]⟩
    [ 
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `63037087515` (`easy_12.dat` #561): 5 terminals, 0 infeasible. -/
def t63037087515 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 6, 7]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `96213649901` (`easy_12.dat` #695): 5 terminals, 0 infeasible. -/
def t96213649901 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `184497806055` (`easy_12.dat` #724): 5 terminals, 0 infeasible. -/
def t184497806055 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `220582972141` (`easy_12.dat` #834): 5 terminals, 0 infeasible. -/
def t220582972141 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `62238031819` (`easy_13.dat` #44): 5 terminals, 0 infeasible. -/
def t62238031819 : LpCaseTree :=
  .split ⟨.quad, [7, 0, 6, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `224599395263` (`easy_13.dat` #45): 15 terminals, 0 infeasible. -/
def t224599395263 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 8, 9]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `226556732647` (`easy_13.dat` #68): 9 terminals, 0 infeasible. -/
def t226556732647 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `93406012484` (`easy_13.dat` #80): 9 terminals, 0 infeasible. -/
def t93406012484 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 7]⟩
    [ 
      .split ⟨.quad, [1, 0, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `205697921664` (`easy_13.dat` #174): 5 terminals, 0 infeasible. -/
def t205697921664 : LpCaseTree :=
  .split ⟨.quad, [7, 3, 2, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `46519712146` (`easy_13.dat` #187): 5 terminals, 0 infeasible. -/
def t46519712146 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 6, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `218756368829` (`easy_13.dat` #260): 15 terminals, 0 infeasible. -/
def t218756368829 : LpCaseTree :=
  .split ⟨.quad, [6, 4, 3, 7]⟩
    [ 
      .split ⟨.pent, [10, 0, 5, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `23052108091` (`easy_13.dat` #395): 5 terminals, 0 infeasible. -/
def t23052108091 : LpCaseTree :=
  .split ⟨.quad, [9, 2, 1, 10]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `154341430216` (`easy_13.dat` #428): 5 terminals, 0 infeasible. -/
def t154341430216 : LpCaseTree :=
  .split ⟨.quad, [5, 3, 2, 9]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `47321147294` (`easy_13.dat` #435): 5 terminals, 0 infeasible. -/
def t47321147294 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `19940774062` (`easy_13.dat` #549): 5 terminals, 0 infeasible. -/
def t19940774062 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `245967563371` (`easy_13.dat` #619): 5 terminals, 0 infeasible. -/
def t245967563371 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 2, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `27794260922` (`easy_13.dat` #765): 5 terminals, 0 infeasible. -/
def t27794260922 : LpCaseTree :=
  .split ⟨.quad, [6, 5, 8, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `248886505843` (`easy_13.dat` #783): 5 terminals, 0 infeasible. -/
def t248886505843 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `225201709398` (`easy_13.dat` #787): 5 terminals, 0 infeasible. -/
def t225201709398 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `71361914409` (`easy_13.dat` #885): 17 terminals, 0 infeasible. -/
def t71361914409 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [11, 12, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [11, 12, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [11, 12, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `179848114045` (`easy_14.dat` #43): 5 terminals, 0 infeasible. -/
def t179848114045 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `145974217847` (`easy_14.dat` #59): 5 terminals, 0 infeasible. -/
def t145974217847 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `26415177157` (`easy_14.dat` #96): 15 terminals, 0 infeasible. -/
def t26415177157 : LpCaseTree :=
  .split ⟨.quad, [11, 6, 7, 12]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `174247163045` (`easy_14.dat` #181): 5 terminals, 0 infeasible. -/
def t174247163045 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `163183959839` (`easy_14.dat` #182): 5 terminals, 0 infeasible. -/
def t163183959839 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `138654057097` (`easy_14.dat` #184): 5 terminals, 0 infeasible. -/
def t138654057097 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `24966962583` (`easy_14.dat` #337): 5 terminals, 0 infeasible. -/
def t24966962583 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `22579094342` (`easy_14.dat` #363): 5 terminals, 0 infeasible. -/
def t22579094342 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 6, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `13396135145` (`easy_14.dat` #376): 13 terminals, 0 infeasible. -/
def t13396135145 : LpCaseTree :=
  .split ⟨.quad, [6, 5, 9, 12]⟩
    [ 
      .split ⟨.quad, [0, 4, 5, 6]⟩
        [ 
          .split ⟨.quad, [5, 3, 8, 9]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `46867563516` (`easy_14.dat` #436): 5 terminals, 0 infeasible. -/
def t46867563516 : LpCaseTree :=
  .split ⟨.quad, [6, 5, 8, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `239569210813` (`easy_14.dat` #496): 25 terminals, 0 infeasible. -/
def t239569210813 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `41053160057` (`easy_14.dat` #528): 9 terminals, 0 infeasible. -/
def t41053160057 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .split ⟨.quad, [11, 6, 7, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `250379175175` (`easy_14.dat` #556): 21 terminals, 3 infeasible. -/
def t250379175175 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.pent, [9, 10, 11, 6, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `128782498396` (`easy_14.dat` #683): 5 terminals, 0 infeasible. -/
def t128782498396 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `87168897512` (`easy_14.dat` #728): 5 terminals, 0 infeasible. -/
def t87168897512 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `57290919651` (`easy_14.dat` #730): 5 terminals, 0 infeasible. -/
def t57290919651 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `230775057853` (`easy_14.dat` #765): 5 terminals, 0 infeasible. -/
def t230775057853 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `191026754154` (`easy_14.dat` #791): 9 terminals, 0 infeasible. -/
def t191026754154 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.quad, [7, 3, 2, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `195512614336` (`easy_14.dat` #829): 31 terminals, 3 infeasible. -/
def t195512614336 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .split ⟨.pent, [10, 0, 5, 6, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.pent, [10, 0, 5, 6, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `195966920830` (`easy_15.dat` #73): 5 terminals, 0 infeasible. -/
def t195966920830 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `126700205719` (`easy_15.dat` #85): 5 terminals, 0 infeasible. -/
def t126700205719 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `113860448491` (`easy_15.dat` #122): 45 terminals, 0 infeasible. -/
def t113860448491 : LpCaseTree :=
  .split ⟨.quad, [8, 9, 10, 11]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `212351474126` (`easy_15.dat` #223): 5 terminals, 0 infeasible. -/
def t212351474126 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `211486284142` (`easy_15.dat` #409): 11 terminals, 0 infeasible. -/
def t211486284142 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `238539288825` (`easy_15.dat` #414): 21 terminals, 0 infeasible. -/
def t238539288825 : LpCaseTree :=
  .split ⟨.quad, [10, 5, 11, 12]⟩
    [ 
      .split ⟨.quad, [12, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [12, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [12, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [12, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `230073298386` (`easy_15.dat` #454): 5 terminals, 0 infeasible. -/
def t230073298386 : LpCaseTree :=
  .split ⟨.quad, [12, 6, 5, 13]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `227441642446` (`easy_15.dat` #597): 5 terminals, 0 infeasible. -/
def t227441642446 : LpCaseTree :=
  .split ⟨.quad, [9, 2, 10, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `103206272348` (`easy_15.dat` #816): 13 terminals, 0 infeasible. -/
def t103206272348 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [5, 3, 9, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [5, 3, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `95386456814` (`easy_16.dat` #27): 9 terminals, 0 infeasible. -/
def t95386456814 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 6, 8]⟩
    [ 
      .split ⟨.quad, [11, 5, 7, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `186270808093` (`easy_16.dat` #54): 5 terminals, 0 infeasible. -/
def t186270808093 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `118191535532` (`easy_16.dat` #292): 5 terminals, 0 infeasible. -/
def t118191535532 : LpCaseTree :=
  .split ⟨.quad, [7, 0, 6, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `180552190171` (`easy_16.dat` #437): 9 terminals, 0 infeasible. -/
def t180552190171 : LpCaseTree :=
  .split ⟨.quad, [12, 5, 6, 7]⟩
    [ 
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `216661698775` (`easy_16.dat` #487): 21 terminals, 6 infeasible. -/
def t216661698775 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.pent, [9, 10, 0, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, true, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `83055791901` (`easy_16.dat` #530): 31 terminals, 0 infeasible. -/
def t83055791901 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p6, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.pent, [0, 1, 2, 3, 4]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `105615380550` (`easy_16.dat` #641): 5 terminals, 0 infeasible. -/
def t105615380550 : LpCaseTree :=
  .split ⟨.quad, [12, 6, 5, 13]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `147297845306` (`easy_16.dat` #742): 5 terminals, 0 infeasible. -/
def t147297845306 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `28006928060` (`easy_16.dat` #751): 15 terminals, 0 infeasible. -/
def t28006928060 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `52701588192` (`easy_16.dat` #776): 5 terminals, 0 infeasible. -/
def t52701588192 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `207249637395` (`easy_17.dat` #124): 5 terminals, 0 infeasible. -/
def t207249637395 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `199200608215` (`easy_17.dat` #185): 5 terminals, 0 infeasible. -/
def t199200608215 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 2, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `127770925589` (`easy_17.dat` #201): 9 terminals, 0 infeasible. -/
def t127770925589 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 8, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `135129025736` (`easy_17.dat` #241): 15 terminals, 0 infeasible. -/
def t135129025736 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.pent, [10, 0, 5, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `194949625104` (`easy_17.dat` #289): 5 terminals, 0 infeasible. -/
def t194949625104 : LpCaseTree :=
  .split ⟨.quad, [9, 0, 10, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `190313802481` (`easy_17.dat` #300): 9 terminals, 0 infeasible. -/
def t190313802481 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 2, 7]⟩
    [ 
      .split ⟨.quad, [10, 0, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `182613472538` (`easy_17.dat` #302): 9 terminals, 0 infeasible. -/
def t182613472538 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 0, 6, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `121582585038` (`easy_17.dat` #362): 11 terminals, 3 infeasible. -/
def t121582585038 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `182169930819` (`easy_17.dat` #405): 5 terminals, 0 infeasible. -/
def t182169930819 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `60661713932` (`easy_17.dat` #447): 9 terminals, 0 infeasible. -/
def t60661713932 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [9, 2, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `224680018300` (`easy_17.dat` #450): 5 terminals, 0 infeasible. -/
def t224680018300 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `155449324866` (`easy_17.dat` #476): 9 terminals, 0 infeasible. -/
def t155449324866 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [7, 6, 8, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `144158557955` (`easy_17.dat` #500): 5 terminals, 0 infeasible. -/
def t144158557955 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `96407516938` (`easy_17.dat` #560): 5 terminals, 0 infeasible. -/
def t96407516938 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `18909647056` (`easy_17.dat` #610): 9 terminals, 0 infeasible. -/
def t18909647056 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 6, 7]⟩
    [ 
      .split ⟨.quad, [11, 0, 5, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `139176081955` (`easy_17.dat` #694): 5 terminals, 0 infeasible. -/
def t139176081955 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `128394227052` (`easy_17.dat` #787): 9 terminals, 0 infeasible. -/
def t128394227052 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .split ⟨.quad, [10, 2, 1, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `250904883332` (`easy_17.dat` #788): 5 terminals, 0 infeasible. -/
def t250904883332 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `109537739131` (`easy_18.dat` #68): 9 terminals, 0 infeasible. -/
def t109537739131 : LpCaseTree :=
  .split ⟨.quad, [9, 0, 5, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 5, 6, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `169371400957` (`easy_18.dat` #99): 5 terminals, 0 infeasible. -/
def t169371400957 : LpCaseTree :=
  .split ⟨.quad, [10, 11, 12, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `202154465934` (`easy_18.dat` #125): 5 terminals, 0 infeasible. -/
def t202154465934 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 2, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `15806819252` (`easy_18.dat` #172): 11 terminals, 5 infeasible. -/
def t15806819252 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `104351773923` (`easy_18.dat` #280): 5 terminals, 0 infeasible. -/
def t104351773923 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `98261023404` (`easy_18.dat` #370): 13 terminals, 0 infeasible. -/
def t98261023404 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [10, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [7, 0, 6, 8]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `210113251810` (`easy_18.dat` #439): 5 terminals, 0 infeasible. -/
def t210113251810 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `116080884798` (`easy_18.dat` #471): 5 terminals, 0 infeasible. -/
def t116080884798 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `136128967410` (`easy_18.dat` #480): 5 terminals, 0 infeasible. -/
def t136128967410 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `34372176123` (`easy_18.dat` #615): 5 terminals, 0 infeasible. -/
def t34372176123 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `170782427215` (`easy_18.dat` #730): 5 terminals, 0 infeasible. -/
def t170782427215 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `245450642887` (`easy_19.dat` #132): 5 terminals, 0 infeasible. -/
def t245450642887 : LpCaseTree :=
  .split ⟨.quad, [7, 3, 2, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `103699420180` (`easy_19.dat` #150): 5 terminals, 0 infeasible. -/
def t103699420180 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `142041399641` (`easy_19.dat` #168): 5 terminals, 0 infeasible. -/
def t142041399641 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 6, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `120279245231` (`easy_19.dat` #183): 9 terminals, 0 infeasible. -/
def t120279245231 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 6, 7]⟩
    [ 
      .split ⟨.quad, [8, 2, 9, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `209433473083` (`easy_19.dat` #334): 5 terminals, 0 infeasible. -/
def t209433473083 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `144731567951` (`easy_19.dat` #357): 5 terminals, 0 infeasible. -/
def t144731567951 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `135218534957` (`easy_19.dat` #417): 5 terminals, 0 infeasible. -/
def t135218534957 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `24362730064` (`easy_19.dat` #484): 9 terminals, 0 infeasible. -/
def t24362730064 : LpCaseTree :=
  .split ⟨.quad, [7, 0, 6, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 6, 5, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `224962478003` (`easy_19.dat` #538): 5 terminals, 0 infeasible. -/
def t224962478003 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `240902736110` (`easy_19.dat` #548): 9 terminals, 0 infeasible. -/
def t240902736110 : LpCaseTree :=
  .split ⟨.quad, [7, 0, 6, 9]⟩
    [ 
      .split ⟨.quad, [0, 4, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `251696495407` (`easy_19.dat` #569): 5 terminals, 0 infeasible. -/
def t251696495407 : LpCaseTree :=
  .split ⟨.quad, [9, 2, 10, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `8332565827` (`easy_19.dat` #636): 5 terminals, 0 infeasible. -/
def t8332565827 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `120074519419` (`easy_19.dat` #648): 5 terminals, 0 infeasible. -/
def t120074519419 : LpCaseTree :=
  .split ⟨.quad, [5, 3, 8, 9]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `93657835054` (`easy_19.dat` #696): 9 terminals, 0 infeasible. -/
def t93657835054 : LpCaseTree :=
  .split ⟨.quad, [9, 0, 10, 11]⟩
    [ 
      .split ⟨.quad, [7, 8, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `70023342545` (`easy_19.dat` #712): 5 terminals, 0 infeasible. -/
def t70023342545 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `215237018681` (`easy_2.dat` #5): 5 terminals, 0 infeasible. -/
def t215237018681 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `128654189196` (`easy_2.dat` #7): 9 terminals, 0 infeasible. -/
def t128654189196 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `29635262505` (`easy_2.dat` #12): 13 terminals, 0 infeasible. -/
def t29635262505 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [11, 8, 7, 5]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `51222125776` (`easy_2.dat` #15): 5 terminals, 0 infeasible. -/
def t51222125776 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `66514811350` (`easy_2.dat` #20): 9 terminals, 0 infeasible. -/
def t66514811350 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `165331052876` (`easy_2.dat` #25): 5 terminals, 0 infeasible. -/
def t165331052876 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `125634241970` (`easy_2.dat` #53): 5 terminals, 0 infeasible. -/
def t125634241970 : LpCaseTree :=
  .split ⟨.quad, [8, 0, 5, 9]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `43458636485` (`easy_2.dat` #60): 9 terminals, 0 infeasible. -/
def t43458636485 : LpCaseTree :=
  .split ⟨.quad, [6, 2, 9, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [11, 7, 5, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `15293900842` (`easy_2.dat` #69): 5 terminals, 0 infeasible. -/
def t15293900842 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `31118340219` (`easy_2.dat` #76): 5 terminals, 0 infeasible. -/
def t31118340219 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `87864610237` (`easy_2.dat` #87): 13 terminals, 0 infeasible. -/
def t87864610237 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 8, 7, 11]⟩
        [ 
          .split ⟨.quad, [12, 6, 9, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `247802476816` (`easy_2.dat` #90): 9 terminals, 0 infeasible. -/
def t247802476816 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ]
    ]

/-- `177867469382` (`easy_2.dat` #92): 5 terminals, 0 infeasible. -/
def t177867469382 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `34552395227` (`easy_2.dat` #96): 9 terminals, 0 infeasible. -/
def t34552395227 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `189365423706` (`easy_2.dat` #97): 9 terminals, 0 infeasible. -/
def t189365423706 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `93267179362` (`easy_2.dat` #101): 5 terminals, 0 infeasible. -/
def t93267179362 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `21241242399` (`easy_2.dat` #120): 5 terminals, 0 infeasible. -/
def t21241242399 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `107159450824` (`easy_2.dat` #122): 25 terminals, 0 infeasible. -/
def t107159450824 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [8, 1, 7, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [8, 1, 7, 10]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `208444469082` (`easy_2.dat` #129): 13 terminals, 0 infeasible. -/
def t208444469082 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [1, 0, 6, 7]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `99094226829` (`easy_2.dat` #132): 9 terminals, 0 infeasible. -/
def t99094226829 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 8]⟩
    [ 
      .split ⟨.quad, [6, 2, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `205120383991` (`easy_2.dat` #137): 17 terminals, 0 infeasible. -/
def t205120383991 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `34469525277` (`easy_2.dat` #148): 9 terminals, 0 infeasible. -/
def t34469525277 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [5, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `129674608883` (`easy_2.dat` #149): 5 terminals, 0 infeasible. -/
def t129674608883 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `143863701704` (`easy_2.dat` #151): 5 terminals, 0 infeasible. -/
def t143863701704 : LpCaseTree :=
  .split ⟨.quad, [6, 2, 8, 9]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `2457515115` (`easy_2.dat` #163): 13 terminals, 0 infeasible. -/
def t2457515115 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [8, 2, 1, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [8, 2, 1, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `73142613316` (`easy_2.dat` #164): 13 terminals, 0 infeasible. -/
def t73142613316 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .split ⟨.quad, [11, 7, 5, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `39102870782` (`easy_2.dat` #182): 25 terminals, 0 infeasible. -/
def t39102870782 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .split ⟨.quad, [5, 2, 7, 8]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `189718207466` (`easy_2.dat` #192): 9 terminals, 0 infeasible. -/
def t189718207466 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [4, 3, 2, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `45659588418` (`easy_2.dat` #197): 5 terminals, 0 infeasible. -/
def t45659588418 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `155838748228` (`easy_2.dat` #211): 5 terminals, 0 infeasible. -/
def t155838748228 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `163902294554` (`easy_2.dat` #213): 21 terminals, 0 infeasible. -/
def t163902294554 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `155697230122` (`easy_2.dat` #225): 9 terminals, 0 infeasible. -/
def t155697230122 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `206180970700` (`easy_2.dat` #232): 5 terminals, 0 infeasible. -/
def t206180970700 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `153414258587` (`easy_2.dat` #240): 5 terminals, 0 infeasible. -/
def t153414258587 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `151900278591` (`easy_2.dat` #258): 5 terminals, 0 infeasible. -/
def t151900278591 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `203083441532` (`easy_2.dat` #262): 9 terminals, 0 infeasible. -/
def t203083441532 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `119559217589` (`easy_2.dat` #263): 5 terminals, 0 infeasible. -/
def t119559217589 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `213523389128` (`easy_2.dat` #268): 5 terminals, 0 infeasible. -/
def t213523389128 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `32345090522` (`easy_2.dat` #272): 9 terminals, 0 infeasible. -/
def t32345090522 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `220796296707` (`easy_2.dat` #274): 5 terminals, 0 infeasible. -/
def t220796296707 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `247130363001` (`easy_2.dat` #282): 9 terminals, 0 infeasible. -/
def t247130363001 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `199640295300` (`easy_2.dat` #298): 37 terminals, 0 infeasible. -/
def t199640295300 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `10356760764` (`easy_2.dat` #302): 21 terminals, 0 infeasible. -/
def t10356760764 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `84689232090` (`easy_2.dat` #309): 5 terminals, 0 infeasible. -/
def t84689232090 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `167828282169` (`easy_2.dat` #310): 5 terminals, 0 infeasible. -/
def t167828282169 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `57080496645` (`easy_2.dat` #330): 25 terminals, 0 infeasible. -/
def t57080496645 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `138200609784` (`easy_2.dat` #335): 5 terminals, 0 infeasible. -/
def t138200609784 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `218943750503` (`easy_2.dat` #346): 5 terminals, 0 infeasible. -/
def t218943750503 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `114241299799` (`easy_2.dat` #350): 5 terminals, 0 infeasible. -/
def t114241299799 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `249744728362` (`easy_2.dat` #351): 25 terminals, 0 infeasible. -/
def t249744728362 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [1, 0, 6, 7]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [1, 0, 6, 7]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `215182233720` (`easy_2.dat` #353): 9 terminals, 0 infeasible. -/
def t215182233720 : LpCaseTree :=
  .split ⟨.quad, [9, 8, 10, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [12, 4, 6, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `32794566830` (`easy_2.dat` #356): 5 terminals, 0 infeasible. -/
def t32794566830 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `159869415516` (`easy_2.dat` #374): 13 terminals, 0 infeasible. -/
def t159869415516 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `161675749680` (`easy_2.dat` #377): 5 terminals, 0 infeasible. -/
def t161675749680 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `11791965047` (`easy_2.dat` #397): 5 terminals, 0 infeasible. -/
def t11791965047 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `148654087307` (`easy_2.dat` #406): 9 terminals, 0 infeasible. -/
def t148654087307 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 0, 4, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `82871836190` (`easy_2.dat` #408): 9 terminals, 0 infeasible. -/
def t82871836190 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 0, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `34082929980` (`easy_2.dat` #410): 9 terminals, 0 infeasible. -/
def t34082929980 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 8]⟩
    [ 
      .split ⟨.quad, [6, 2, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `100536039457` (`easy_2.dat` #416): 5 terminals, 0 infeasible. -/
def t100536039457 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `14335870163` (`easy_2.dat` #421): 5 terminals, 0 infeasible. -/
def t14335870163 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `69982909226` (`easy_2.dat` #423): 9 terminals, 0 infeasible. -/
def t69982909226 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `235206442572` (`easy_2.dat` #429): 5 terminals, 0 infeasible. -/
def t235206442572 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `95653008789` (`easy_2.dat` #430): 9 terminals, 0 infeasible. -/
def t95653008789 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `234875406416` (`easy_2.dat` #432): 5 terminals, 0 infeasible. -/
def t234875406416 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `201558987883` (`easy_2.dat` #438): 9 terminals, 0 infeasible. -/
def t201558987883 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `68285849590` (`easy_2.dat` #447): 5 terminals, 0 infeasible. -/
def t68285849590 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `201843411127` (`easy_20.dat` #67): 11 terminals, 3 infeasible. -/
def t201843411127 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `119368198530` (`easy_20.dat` #69): 9 terminals, 0 infeasible. -/
def t119368198530 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [7, 3, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `99616756837` (`easy_20.dat` #132): 5 terminals, 0 infeasible. -/
def t99616756837 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `80894294056` (`easy_20.dat` #182): 5 terminals, 0 infeasible. -/
def t80894294056 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `211566906925` (`easy_20.dat` #325): 5 terminals, 0 infeasible. -/
def t211566906925 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `150397346479` (`easy_20.dat` #344): 5 terminals, 0 infeasible. -/
def t150397346479 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `118841024802` (`easy_20.dat` #347): 5 terminals, 0 infeasible. -/
def t118841024802 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `96944212495` (`easy_20.dat` #377): 5 terminals, 0 infeasible. -/
def t96944212495 : LpCaseTree :=
  .split ⟨.quad, [9, 2, 10, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `153393823657` (`easy_20.dat` #466): 5 terminals, 0 infeasible. -/
def t153393823657 : LpCaseTree :=
  .split ⟨.quad, [11, 0, 5, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `135113768992` (`easy_20.dat` #526): 5 terminals, 0 infeasible. -/
def t135113768992 : LpCaseTree :=
  .split ⟨.quad, [11, 6, 5, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `227748973039` (`easy_20.dat` #646): 5 terminals, 0 infeasible. -/
def t227748973039 : LpCaseTree :=
  .split ⟨.quad, [8, 6, 11, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `131863321179` (`easy_20.dat` #666): 5 terminals, 0 infeasible. -/
def t131863321179 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `207710175290` (`easy_20.dat` #670): 15 terminals, 0 infeasible. -/
def t207710175290 : LpCaseTree :=
  .split ⟨.quad, [6, 4, 3, 7]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `103572230249` (`easy_20.dat` #705): 5 terminals, 0 infeasible. -/
def t103572230249 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `33461137352` (`easy_20.dat` #747): 5 terminals, 0 infeasible. -/
def t33461137352 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `50386106164` (`easy_20.dat` #828): 9 terminals, 0 infeasible. -/
def t50386106164 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [7, 3, 9, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `223795397921` (`easy_21.dat` #0): 13 terminals, 0 infeasible. -/
def t223795397921 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 7]⟩
    [ 
      .split ⟨.quad, [8, 0, 6, 9]⟩
        [ 
          .split ⟨.quad, [0, 4, 5, 6]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `103773894310` (`easy_21.dat` #17): 5 terminals, 0 infeasible. -/
def t103773894310 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `10294641528` (`easy_21.dat` #54): 13 terminals, 0 infeasible. -/
def t10294641528 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 0, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [11, 5, 6, 8]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `211202410018` (`easy_21.dat` #109): 5 terminals, 0 infeasible. -/
def t211202410018 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `161169406084` (`easy_21.dat` #162): 5 terminals, 0 infeasible. -/
def t161169406084 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `164118962304` (`easy_21.dat` #305): 5 terminals, 0 infeasible. -/
def t164118962304 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `231915053919` (`easy_21.dat` #307): 5 terminals, 0 infeasible. -/
def t231915053919 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `167623491354` (`easy_21.dat` #378): 9 terminals, 0 infeasible. -/
def t167623491354 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [9, 2, 10, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `108021470283` (`easy_21.dat` #586): 5 terminals, 0 infeasible. -/
def t108021470283 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `225780368738` (`easy_21.dat` #602): 5 terminals, 0 infeasible. -/
def t225780368738 : LpCaseTree :=
  .split ⟨.quad, [11, 6, 5, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `119822794938` (`easy_21.dat` #688): 5 terminals, 0 infeasible. -/
def t119822794938 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `177139074557` (`easy_21.dat` #752): 5 terminals, 0 infeasible. -/
def t177139074557 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `26351628975` (`easy_21.dat` #792): 5 terminals, 0 infeasible. -/
def t26351628975 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `67978455430` (`easy_21.dat` #845): 15 terminals, 0 infeasible. -/
def t67978455430 : LpCaseTree :=
  .split ⟨.quad, [8, 3, 2, 9]⟩
    [ 
      .split ⟨.pent, [0, 4, 5, 6, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `9883991306` (`easy_21.dat` #870): 21 terminals, 0 infeasible. -/
def t9883991306 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .split ⟨.pent, [0, 4, 5, 6, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `75330736899` (`easy_22.dat` #518): 5 terminals, 0 infeasible. -/
def t75330736899 : LpCaseTree :=
  .split ⟨.quad, [0, 5, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `238138683456` (`easy_22.dat` #647): 5 terminals, 0 infeasible. -/
def t238138683456 : LpCaseTree :=
  .split ⟨.quad, [11, 0, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `149438122187` (`easy_22.dat` #727): 5 terminals, 0 infeasible. -/
def t149438122187 : LpCaseTree :=
  .split ⟨.quad, [0, 5, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `169726202209` (`easy_22.dat` #907): 5 terminals, 0 infeasible. -/
def t169726202209 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `159155890289` (`easy_22.dat` #928): 5 terminals, 0 infeasible. -/
def t159155890289 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `115126142634` (`easy_22.dat` #955): 5 terminals, 0 infeasible. -/
def t115126142634 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `21830948200` (`easy_22.dat` #967): 5 terminals, 0 infeasible. -/
def t21830948200 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p6, false, [], [], []⟩
    ]

/-- `131235168653` (`easy_23.dat` #312): 5 terminals, 0 infeasible. -/
def t131235168653 : LpCaseTree :=
  .split ⟨.quad, [0, 5, 6, 7]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `195199855441` (`easy_23.dat` #343): 5 terminals, 0 infeasible. -/
def t195199855441 : LpCaseTree :=
  .split ⟨.quad, [0, 5, 6, 7]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `218088675456` (`easy_23.dat` #346): 5 terminals, 0 infeasible. -/
def t218088675456 : LpCaseTree :=
  .split ⟨.quad, [11, 6, 7, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `12052651595` (`easy_23.dat` #648): 11 terminals, 0 infeasible. -/
def t12052651595 : LpCaseTree :=
  .split ⟨.pent, [0, 5, 6, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `124346922881` (`easy_23.dat` #838): 11 terminals, 3 infeasible. -/
def t124346922881 : LpCaseTree :=
  .split ⟨.pent, [0, 5, 6, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩
    ]

/-- `149435261210` (`easy_24.dat` #8): 5 terminals, 0 infeasible. -/
def t149435261210 : LpCaseTree :=
  .split ⟨.quad, [11, 6, 7, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `206134563629` (`easy_24.dat` #184): 11 terminals, 3 infeasible. -/
def t206134563629 : LpCaseTree :=
  .split ⟨.pent, [11, 0, 6, 7, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩
    ]

/-- `62059307362` (`easy_24.dat` #198): 11 terminals, 0 infeasible. -/
def t62059307362 : LpCaseTree :=
  .split ⟨.pent, [11, 0, 6, 7, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `178064838768` (`easy_24.dat` #332): 5 terminals, 0 infeasible. -/
def t178064838768 : LpCaseTree :=
  .split ⟨.quad, [7, 6, 9, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `125251448736` (`easy_24.dat` #513): 9 terminals, 0 infeasible. -/
def t125251448736 : LpCaseTree :=
  .split ⟨.quad, [0, 5, 6, 7]⟩
    [ 
      .split ⟨.quad, [6, 4, 3, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `48166165766` (`easy_3.dat` #0): 21 terminals, 0 infeasible. -/
def t48166165766 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `75583744203` (`easy_3.dat` #4): 5 terminals, 0 infeasible. -/
def t75583744203 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `11799365755` (`easy_3.dat` #6): 13 terminals, 0 infeasible. -/
def t11799365755 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [12, 6, 9, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `59408556784` (`easy_3.dat` #14): 9 terminals, 0 infeasible. -/
def t59408556784 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `26407840449` (`easy_3.dat` #15): 9 terminals, 0 infeasible. -/
def t26407840449 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `81829394513` (`easy_3.dat` #18): 9 terminals, 0 infeasible. -/
def t81829394513 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `108156489459` (`easy_3.dat` #19): 13 terminals, 0 infeasible. -/
def t108156489459 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `107096839627` (`easy_3.dat` #21): 13 terminals, 0 infeasible. -/
def t107096839627 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [6, 2, 9, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [10, 9, 8, 11]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `91185198256` (`easy_3.dat` #34): 9 terminals, 0 infeasible. -/
def t91185198256 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `206983657748` (`easy_3.dat` #47): 5 terminals, 0 infeasible. -/
def t206983657748 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `24522692989` (`easy_3.dat` #50): 5 terminals, 0 infeasible. -/
def t24522692989 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `2757485004` (`easy_3.dat` #62): 5 terminals, 0 infeasible. -/
def t2757485004 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `143898391447` (`easy_3.dat` #66): 5 terminals, 0 infeasible. -/
def t143898391447 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `106829615757` (`easy_3.dat` #67): 5 terminals, 0 infeasible. -/
def t106829615757 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `64553506434` (`easy_3.dat` #68): 5 terminals, 0 infeasible. -/
def t64553506434 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `201829675557` (`easy_3.dat` #69): 9 terminals, 0 infeasible. -/
def t201829675557 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [10, 4, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `17584252653` (`easy_3.dat` #73): 5 terminals, 0 infeasible. -/
def t17584252653 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `103049949196` (`easy_3.dat` #81): 9 terminals, 0 infeasible. -/
def t103049949196 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `227049081516` (`easy_3.dat` #84): 9 terminals, 0 infeasible. -/
def t227049081516 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [4, 3, 5, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `248989633715` (`easy_3.dat` #87): 5 terminals, 0 infeasible. -/
def t248989633715 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `30389300048` (`easy_3.dat` #91): 25 terminals, 0 infeasible. -/
def t30389300048 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [4, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [4, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `157114107233` (`easy_3.dat` #99): 21 terminals, 0 infeasible. -/
def t157114107233 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [11, 7, 5, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [11, 7, 5, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [11, 7, 5, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [11, 7, 5, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `150534658862` (`easy_3.dat` #102): 5 terminals, 0 infeasible. -/
def t150534658862 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `211931583471` (`easy_3.dat` #108): 21 terminals, 0 infeasible. -/
def t211931583471 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [1, 0, 5, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [1, 0, 5, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [1, 0, 5, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [1, 0, 5, 7]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `157797184794` (`easy_3.dat` #111): 5 terminals, 0 infeasible. -/
def t157797184794 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `225385567504` (`easy_3.dat` #121): 29 terminals, 0 infeasible. -/
def t225385567504 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [6, 2, 9, 10]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .split ⟨.quad, [6, 2, 9, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ]
    ]

/-- `20525292626` (`easy_3.dat` #149): 17 terminals, 0 infeasible. -/
def t20525292626 : LpCaseTree :=
  .split ⟨.quad, [6, 2, 9, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [11, 7, 5, 12]⟩
        [ 
          .split ⟨.quad, [0, 1, 2, 3]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .split ⟨.quad, [0, 3, 4, 5]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `85838002161` (`easy_3.dat` #151): 13 terminals, 0 infeasible. -/
def t85838002161 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 9, 8, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [11, 7, 5, 12]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `63780392795` (`easy_3.dat` #155): 5 terminals, 0 infeasible. -/
def t63780392795 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `162594631030` (`easy_3.dat` #158): 5 terminals, 0 infeasible. -/
def t162594631030 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `205031032033` (`easy_3.dat` #161): 5 terminals, 0 infeasible. -/
def t205031032033 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `44311028148` (`easy_3.dat` #166): 5 terminals, 0 infeasible. -/
def t44311028148 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `16606835581` (`easy_3.dat` #175): 45 terminals, 0 infeasible. -/
def t16606835581 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .split ⟨.quad, [9, 2, 1, 7]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [9, 2, 1, 7]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .split ⟨.quad, [9, 2, 1, 7]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .split ⟨.quad, [9, 2, 1, 7]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .split ⟨.quad, [9, 2, 1, 7]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ]
    ]

/-- `212497062222` (`easy_3.dat` #194): 9 terminals, 0 infeasible. -/
def t212497062222 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `131926538004` (`easy_3.dat` #204): 5 terminals, 0 infeasible. -/
def t131926538004 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `208474118447` (`easy_3.dat` #213): 5 terminals, 0 infeasible. -/
def t208474118447 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 8, 9]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `20942233668` (`easy_3.dat` #216): 5 terminals, 0 infeasible. -/
def t20942233668 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `213340346296` (`easy_3.dat` #240): 13 terminals, 0 infeasible. -/
def t213340346296 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `67870640924` (`easy_3.dat` #242): 5 terminals, 0 infeasible. -/
def t67870640924 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `240612114340` (`easy_3.dat` #246): 5 terminals, 0 infeasible. -/
def t240612114340 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `12055501106` (`easy_3.dat` #252): 5 terminals, 0 infeasible. -/
def t12055501106 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `152735971380` (`easy_3.dat` #257): 21 terminals, 0 infeasible. -/
def t152735971380 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `164769867395` (`easy_3.dat` #259): 5 terminals, 0 infeasible. -/
def t164769867395 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `187762845014` (`easy_3.dat` #264): 5 terminals, 0 infeasible. -/
def t187762845014 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `43203292310` (`easy_3.dat` #267): 57 terminals, 0 infeasible. -/
def t43203292310 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p5, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p6, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [6, 2, 8, 9]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ]
    ]

/-- `61113718086` (`easy_3.dat` #273): 5 terminals, 0 infeasible. -/
def t61113718086 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `85185357759` (`easy_3.dat` #274): 9 terminals, 0 infeasible. -/
def t85185357759 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [4, 3, 2, 6]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `221642761094` (`easy_3.dat` #276): 5 terminals, 0 infeasible. -/
def t221642761094 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p6, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `182459094914` (`easy_3.dat` #278): 5 terminals, 0 infeasible. -/
def t182459094914 : LpCaseTree :=
  .split ⟨.quad, [6, 2, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `125288625342` (`easy_3.dat` #287): 29 terminals, 0 infeasible. -/
def t125288625342 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .split ⟨.quad, [10, 9, 8, 11]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [10, 9, 8, 11]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .split ⟨.quad, [10, 9, 8, 11]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p6, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `65887846355` (`easy_3.dat` #288): 21 terminals, 0 infeasible. -/
def t65887846355 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [6, 2, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p6, false, [], [], []⟩
    ]

/-- `113535394513` (`easy_3.dat` #291): 9 terminals, 0 infeasible. -/
def t113535394513 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `176438347451` (`easy_3.dat` #303): 17 terminals, 0 infeasible. -/
def t176438347451 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [6, 2, 7, 8]⟩
        [ 
          .split ⟨.quad, [1, 0, 9, 10]⟩
            [ 
              .split ⟨.quad, [0, 1, 2, 3]⟩
                [ 
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `150834109178` (`easy_3.dat` #304): 21 terminals, 0 infeasible. -/
def t150834109178 : LpCaseTree :=
  .split ⟨.quad, [8, 2, 1, 9]⟩
    [ 
      .split ⟨.quad, [10, 5, 4, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 5, 4, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 5, 4, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 5, 4, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `229186714352` (`easy_3.dat` #306): 9 terminals, 0 infeasible. -/
def t229186714352 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `89689083992` (`easy_3.dat` #311): 21 terminals, 0 infeasible. -/
def t89689083992 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `113586916220` (`easy_3.dat` #314): 5 terminals, 0 infeasible. -/
def t113586916220 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `33133237057` (`easy_3.dat` #316): 5 terminals, 0 infeasible. -/
def t33133237057 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `159707215674` (`easy_3.dat` #331): 9 terminals, 0 infeasible. -/
def t159707215674 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `204869251998` (`easy_3.dat` #340): 5 terminals, 0 infeasible. -/
def t204869251998 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `10327436083` (`easy_3.dat` #349): 33 terminals, 0 infeasible. -/
def t10327436083 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .split ⟨.quad, [6, 2, 9, 10]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .split ⟨.quad, [6, 2, 9, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .split ⟨.quad, [6, 2, 9, 10]⟩
            [ 
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩
    ]

/-- `5877308286` (`easy_4.dat` #2): 9 terminals, 0 infeasible. -/
def t5877308286 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `43294392725` (`easy_4.dat` #103): 5 terminals, 0 infeasible. -/
def t43294392725 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `99420618891` (`easy_4.dat` #124): 5 terminals, 0 infeasible. -/
def t99420618891 : LpCaseTree :=
  .split ⟨.quad, [5, 3, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `126416502686` (`easy_4.dat` #189): 25 terminals, 0 infeasible. -/
def t126416502686 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `59534542075` (`easy_4.dat` #331): 9 terminals, 0 infeasible. -/
def t59534542075 : LpCaseTree :=
  .split ⟨.quad, [10, 5, 6, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [12, 11, 7, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `141508359990` (`easy_4.dat` #365): 5 terminals, 0 infeasible. -/
def t141508359990 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `194475628294` (`easy_4.dat` #540): 5 terminals, 0 infeasible. -/
def t194475628294 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `118374966151` (`easy_4.dat` #600): 5 terminals, 0 infeasible. -/
def t118374966151 : LpCaseTree :=
  .split ⟨.quad, [1, 0, 7, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `47656451975` (`easy_4.dat` #630): 21 terminals, 0 infeasible. -/
def t47656451975 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .split ⟨.pent, [11, 6, 7, 8, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `158495418174` (`easy_4.dat` #683): 5 terminals, 0 infeasible. -/
def t158495418174 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 6, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `171328238335` (`easy_4.dat` #729): 13 terminals, 0 infeasible. -/
def t171328238335 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [10, 1, 7, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [10, 1, 7, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `16986736888` (`easy_4.dat` #746): 5 terminals, 0 infeasible. -/
def t16986736888 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `245621749109` (`easy_4.dat` #760): 9 terminals, 0 infeasible. -/
def t245621749109 : LpCaseTree :=
  .split ⟨.quad, [7, 0, 6, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [5, 3, 9, 10]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `162326456513` (`easy_4.dat` #763): 5 terminals, 0 infeasible. -/
def t162326456513 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `169975399370` (`easy_4.dat` #853): 5 terminals, 0 infeasible. -/
def t169975399370 : LpCaseTree :=
  .split ⟨.quad, [0, 3, 4, 5]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `74135224952` (`easy_4.dat` #861): 9 terminals, 0 infeasible. -/
def t74135224952 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `102273823769` (`easy_4.dat` #862): 9 terminals, 0 infeasible. -/
def t102273823769 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [9, 0, 4, 10]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `120890775388` (`easy_5.dat` #0): 5 terminals, 0 infeasible. -/
def t120890775388 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `62586200165` (`easy_5.dat` #21): 11 terminals, 5 infeasible. -/
def t62586200165 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, true, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `15608692641` (`easy_5.dat` #44): 5 terminals, 0 infeasible. -/
def t15608692641 : LpCaseTree :=
  .split ⟨.quad, [11, 12, 8, 13]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `32035687009` (`easy_5.dat` #51): 5 terminals, 0 infeasible. -/
def t32035687009 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `23873735141` (`easy_5.dat` #126): 5 terminals, 0 infeasible. -/
def t23873735141 : LpCaseTree :=
  .split ⟨.quad, [5, 3, 6, 7]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `113712638052` (`easy_5.dat` #137): 13 terminals, 0 infeasible. -/
def t113712638052 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .split ⟨.quad, [1, 0, 6, 7]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `163349701747` (`easy_5.dat` #202): 25 terminals, 0 infeasible. -/
def t163349701747 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `142637803518` (`easy_5.dat` #303): 5 terminals, 0 infeasible. -/
def t142637803518 : LpCaseTree :=
  .split ⟨.quad, [12, 5, 6, 7]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `100414090850` (`easy_5.dat` #357): 5 terminals, 0 infeasible. -/
def t100414090850 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `175918863322` (`easy_5.dat` #439): 5 terminals, 0 infeasible. -/
def t175918863322 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `185374424990` (`easy_5.dat` #479): 5 terminals, 0 infeasible. -/
def t185374424990 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `76214963351` (`easy_5.dat` #486): 9 terminals, 0 infeasible. -/
def t76214963351 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [11, 7, 6, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `71524073242` (`easy_5.dat` #501): 9 terminals, 0 infeasible. -/
def t71524073242 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .split ⟨.quad, [10, 0, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `58211170094` (`easy_5.dat` #561): 5 terminals, 0 infeasible. -/
def t58211170094 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 6, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `71594162946` (`easy_5.dat` #579): 5 terminals, 0 infeasible. -/
def t71594162946 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `109941103541` (`easy_5.dat` #625): 5 terminals, 0 infeasible. -/
def t109941103541 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `105582821738` (`easy_5.dat` #701): 5 terminals, 0 infeasible. -/
def t105582821738 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `135058926737` (`easy_5.dat` #759): 5 terminals, 0 infeasible. -/
def t135058926737 : LpCaseTree :=
  .split ⟨.quad, [10, 2, 1, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `77253061528` (`easy_5.dat` #856): 5 terminals, 0 infeasible. -/
def t77253061528 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `232135951716` (`easy_6.dat` #18): 5 terminals, 0 infeasible. -/
def t232135951716 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `30633095151` (`easy_6.dat` #55): 5 terminals, 0 infeasible. -/
def t30633095151 : LpCaseTree :=
  .split ⟨.quad, [11, 2, 1, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `158802651414` (`easy_6.dat` #68): 5 terminals, 0 infeasible. -/
def t158802651414 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `121444100512` (`easy_6.dat` #77): 61 terminals, 0 infeasible. -/
def t121444100512 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .split ⟨.pent, [0, 1, 2, 3, 4]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .split ⟨.pent, [0, 1, 2, 3, 4]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .split ⟨.pent, [0, 1, 2, 3, 4]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .split ⟨.pent, [0, 1, 2, 3, 4]⟩
            [ 
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩,
              .terminal ⟨.p3, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `74262159663` (`easy_6.dat` #98): 5 terminals, 0 infeasible. -/
def t74262159663 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `145414627149` (`easy_6.dat` #167): 11 terminals, 0 infeasible. -/
def t145414627149 : LpCaseTree :=
  .split ⟨.pent, [0, 1, 2, 3, 4]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `182115367206` (`easy_6.dat` #179): 5 terminals, 0 infeasible. -/
def t182115367206 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `158968829505` (`easy_6.dat` #187): 9 terminals, 0 infeasible. -/
def t158968829505 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .split ⟨.quad, [5, 3, 8, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `229539714292` (`easy_6.dat` #227): 5 terminals, 0 infeasible. -/
def t229539714292 : LpCaseTree :=
  .split ⟨.quad, [11, 12, 9, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `36949233439` (`easy_6.dat` #249): 5 terminals, 0 infeasible. -/
def t36949233439 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `53434030211` (`easy_6.dat` #275): 5 terminals, 0 infeasible. -/
def t53434030211 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `43345982389` (`easy_6.dat` #282): 5 terminals, 0 infeasible. -/
def t43345982389 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `82072133889` (`easy_6.dat` #303): 5 terminals, 0 infeasible. -/
def t82072133889 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `131728773107` (`easy_6.dat` #360): 5 terminals, 0 infeasible. -/
def t131728773107 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `235921453124` (`easy_6.dat` #426): 5 terminals, 0 infeasible. -/
def t235921453124 : LpCaseTree :=
  .split ⟨.quad, [11, 8, 7, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `133668458800` (`easy_6.dat` #544): 5 terminals, 0 infeasible. -/
def t133668458800 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `189690818984` (`easy_6.dat` #643): 5 terminals, 0 infeasible. -/
def t189690818984 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `170730591020` (`easy_6.dat` #655): 9 terminals, 0 infeasible. -/
def t170730591020 : LpCaseTree :=
  .split ⟨.quad, [6, 5, 8, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [10, 7, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `93707188364` (`easy_6.dat` #685): 5 terminals, 0 infeasible. -/
def t93707188364 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 12, 13]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `98304487583` (`easy_6.dat` #818): 5 terminals, 0 infeasible. -/
def t98304487583 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `46122798260` (`easy_7.dat` #12): 5 terminals, 0 infeasible. -/
def t46122798260 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 6, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `29390367462` (`easy_7.dat` #134): 5 terminals, 0 infeasible. -/
def t29390367462 : LpCaseTree :=
  .split ⟨.quad, [9, 2, 10, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `77454901584` (`easy_7.dat` #146): 5 terminals, 0 infeasible. -/
def t77454901584 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `247152672618` (`easy_7.dat` #310): 5 terminals, 0 infeasible. -/
def t247152672618 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 2, 7]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `217305234403` (`easy_7.dat` #341): 5 terminals, 0 infeasible. -/
def t217305234403 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `47926490793` (`easy_7.dat` #352): 55 terminals, 0 infeasible. -/
def t47926490793 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.pent, [0, 1, 2, 3, 4]⟩
        [ 
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `40124106623` (`easy_7.dat` #398): 5 terminals, 0 infeasible. -/
def t40124106623 : LpCaseTree :=
  .split ⟨.quad, [5, 4, 3, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `205814967193` (`easy_7.dat` #521): 5 terminals, 0 infeasible. -/
def t205814967193 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `111261201750` (`easy_7.dat` #548): 5 terminals, 0 infeasible. -/
def t111261201750 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 7, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `133663871154` (`easy_7.dat` #574): 5 terminals, 0 infeasible. -/
def t133663871154 : LpCaseTree :=
  .split ⟨.quad, [10, 5, 6, 11]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `222331490807` (`easy_7.dat` #618): 5 terminals, 0 infeasible. -/
def t222331490807 : LpCaseTree :=
  .split ⟨.quad, [7, 3, 9, 10]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `25843054493` (`easy_7.dat` #626): 9 terminals, 0 infeasible. -/
def t25843054493 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 6, 12]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `220280950581` (`easy_7.dat` #661): 5 terminals, 0 infeasible. -/
def t220280950581 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `240922261950` (`easy_7.dat` #699): 9 terminals, 0 infeasible. -/
def t240922261950 : LpCaseTree :=
  .split ⟨.quad, [6, 5, 8, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `28186909322` (`easy_7.dat` #776): 5 terminals, 0 infeasible. -/
def t28186909322 : LpCaseTree :=
  .split ⟨.quad, [10, 0, 5, 11]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `77177675465` (`easy_8.dat` #84): 5 terminals, 0 infeasible. -/
def t77177675465 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `186286977681` (`easy_8.dat` #139): 5 terminals, 0 infeasible. -/
def t186286977681 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `9290908173` (`easy_8.dat` #301): 9 terminals, 0 infeasible. -/
def t9290908173 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 9, 10, 11]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `243834939443` (`easy_8.dat` #455): 13 terminals, 0 infeasible. -/
def t243834939443 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [8, 6, 5, 9]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [8, 6, 5, 9]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ]
    ]

/-- `149861801684` (`easy_8.dat` #776): 5 terminals, 0 infeasible. -/
def t149861801684 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `204182643999` (`easy_8.dat` #883): 5 terminals, 0 infeasible. -/
def t204182643999 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `193481247960` (`easy_8.dat` #916): 5 terminals, 0 infeasible. -/
def t193481247960 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `87297599446` (`easy_8.dat` #941): 9 terminals, 0 infeasible. -/
def t87297599446 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [1, 0, 7, 8]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `184451503950` (`easy_9.dat` #40): 5 terminals, 0 infeasible. -/
def t184451503950 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `38251440127` (`easy_9.dat` #50): 5 terminals, 0 infeasible. -/
def t38251440127 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `78273763440` (`easy_9.dat` #59): 5 terminals, 0 infeasible. -/
def t78273763440 : LpCaseTree :=
  .split ⟨.quad, [9, 10, 11, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `155151082767` (`easy_9.dat` #64): 5 terminals, 0 infeasible. -/
def t155151082767 : LpCaseTree :=
  .split ⟨.quad, [12, 5, 7, 13]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `70856127867` (`easy_9.dat` #89): 5 terminals, 0 infeasible. -/
def t70856127867 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 7, 8]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `12455295246` (`easy_9.dat` #112): 5 terminals, 0 infeasible. -/
def t12455295246 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `151854702353` (`easy_9.dat` #169): 5 terminals, 0 infeasible. -/
def t151854702353 : LpCaseTree :=
  .split ⟨.quad, [7, 6, 10, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `43229898957` (`easy_9.dat` #179): 5 terminals, 0 infeasible. -/
def t43229898957 : LpCaseTree :=
  .split ⟨.quad, [5, 3, 2, 9]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `111714420987` (`easy_9.dat` #316): 5 terminals, 0 infeasible. -/
def t111714420987 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `187425312349` (`easy_9.dat` #425): 5 terminals, 0 infeasible. -/
def t187425312349 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `194852290699` (`easy_9.dat` #644): 5 terminals, 0 infeasible. -/
def t194852290699 : LpCaseTree :=
  .split ⟨.quad, [11, 5, 6, 12]⟩
    [ 
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `181446331627` (`easy_9.dat` #703): 5 terminals, 0 infeasible. -/
def t181446331627 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `131061498271` (`easy_9.dat` #712): 9 terminals, 0 infeasible. -/
def t131061498271 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [7, 0, 6, 8]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `175709173491` (`easy_9.dat` #721): 9 terminals, 0 infeasible. -/
def t175709173491 : LpCaseTree :=
  .split ⟨.quad, [0, 4, 5, 6]⟩
    [ 
      .terminal ⟨.p5, false, [], [], []⟩,
      .split ⟨.quad, [7, 6, 11, 12]⟩
        [ 
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `183222769731` (`easy_9.dat` #858): 5 terminals, 0 infeasible. -/
def t183222769731 : LpCaseTree :=
  .split ⟨.quad, [6, 3, 7, 8]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `45199786119` (`easy_9.dat` #911): 5 terminals, 0 infeasible. -/
def t45199786119 : LpCaseTree :=
  .split ⟨.quad, [8, 0, 6, 9]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p3, false, [], [], []⟩
    ]

/-- `39599353438` (`hard_2.dat` #0): 17 terminals, 0 infeasible. -/
def t39599353438 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .terminal ⟨.p4, false, [], [], []⟩,
      .split ⟨.quad, [0, 3, 4, 5]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .split ⟨.quad, [1, 0, 6, 7]⟩
            [ 
              .split ⟨.quad, [6, 0, 5, 8]⟩
                [ 
                  .terminal ⟨.p5, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p4, false, [], [], []⟩,
                  .terminal ⟨.p3, false, [], [], []⟩
                ],
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩,
              .terminal ⟨.p4, false, [], [], []⟩
            ],
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩,
      .terminal ⟨.p4, false, [], [], []⟩
    ]

/-- `242652038506` (`hard_8.dat` #0): 25 terminals, 0 infeasible. -/
def t242652038506 : LpCaseTree :=
  .split ⟨.quad, [0, 1, 2, 3]⟩
    [ 
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p5, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ],
      .split ⟨.quad, [10, 4, 5, 11]⟩
        [ 
          .terminal ⟨.p4, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p3, false, [], [], []⟩,
          .terminal ⟨.p4, false, [], [], []⟩
        ]
    ]

/-- All 462 (graph id, tree) pairs. -/
def allTrees : List (String × LpCaseTree) :=
  [("229367313231", t229367313231), ("46026013883", t46026013883), ("199733572812", t199733572812), ("181537581203", t181537581203), ("86369567240", t86369567240), ("213347386471", t213347386471), ("178295012702", t178295012702), ("197221015797", t197221015797), ("233072019024", t233072019024), ("94647732523", t94647732523), ("238019115164", t238019115164), ("62672478742", t62672478742), ("57874684911", t57874684911), ("51378360149", t51378360149), ("36621172094", t36621172094), ("214859643337", t214859643337), ("245046698600", t245046698600), ("167303348603", t167303348603), ("232587358497", t232587358497), ("44420845129", t44420845129), ("100872450991", t100872450991), ("249851725458", t249851725458), ("10477128631", t10477128631), ("67080561369", t67080561369), ("212518403727", t212518403727), ("151513077997", t151513077997), ("120808430889", t120808430889), ("85480334995", t85480334995), ("142655941184", t142655941184), ("90297313372", t90297313372), ("53589559927", t53589559927), ("145411049077", t145411049077), ("180896555538", t180896555538), ("92865666145", t92865666145), ("152319053093", t152319053093), ("251818921426", t251818921426), ("146445562730", t146445562730), ("108947910402", t108947910402), ("105156525934", t105156525934), ("111586841555", t111586841555), ("17829919176", t17829919176), ("29383777015", t29383777015), ("62728797023", t62728797023), ("77163246273", t77163246273), ("74389574015", t74389574015), ("222443277122", t222443277122), ("234511714565", t234511714565), ("247295606871", t247295606871), ("223930428697", t223930428697), ("92991475035", t92991475035), ("241602698874", t241602698874), ("79927135476", t79927135476), ("125666511797", t125666511797), ("21943083135", t21943083135), ("233312933979", t233312933979), ("42914567770", t42914567770), ("153129252928", t153129252928), ("68126966034", t68126966034), ("197948745319", t197948745319), ("149036738197", t149036738197), ("44952706223", t44952706223), ("142282162558", t142282162558), ("225248006752", t225248006752), ("204094963109", t204094963109), ("26494148998", t26494148998), ("153662214806", t153662214806), ("95136066519", t95136066519), ("204675168024", t204675168024), ("11078540113", t11078540113), ("200518010919", t200518010919), ("167319765423", t167319765423), ("213323591175", t213323591175), ("226586736615", t226586736615), ("129049243019", t129049243019), ("157383450592", t157383450592), ("14777252572", t14777252572), ("169780381606", t169780381606), ("50329387098", t50329387098), ("116921636014", t116921636014), ("43362603887", t43362603887), ("224222535931", t224222535931), ("228609753490", t228609753490), ("117491489162", t117491489162), ("150404678030", t150404678030), ("99747768328", t99747768328), ("66478346114", t66478346114), ("3334037814", t3334037814), ("33029157920", t33029157920), ("63037087515", t63037087515), ("96213649901", t96213649901), ("184497806055", t184497806055), ("220582972141", t220582972141), ("62238031819", t62238031819), ("224599395263", t224599395263), ("226556732647", t226556732647), ("93406012484", t93406012484), ("205697921664", t205697921664), ("46519712146", t46519712146), ("218756368829", t218756368829), ("23052108091", t23052108091), ("154341430216", t154341430216), ("47321147294", t47321147294), ("19940774062", t19940774062), ("245967563371", t245967563371), ("27794260922", t27794260922), ("248886505843", t248886505843), ("225201709398", t225201709398), ("71361914409", t71361914409), ("179848114045", t179848114045), ("145974217847", t145974217847), ("26415177157", t26415177157), ("174247163045", t174247163045), ("163183959839", t163183959839), ("138654057097", t138654057097), ("24966962583", t24966962583), ("22579094342", t22579094342), ("13396135145", t13396135145), ("46867563516", t46867563516), ("239569210813", t239569210813), ("41053160057", t41053160057), ("250379175175", t250379175175), ("128782498396", t128782498396), ("87168897512", t87168897512), ("57290919651", t57290919651), ("230775057853", t230775057853), ("191026754154", t191026754154), ("195512614336", t195512614336), ("195966920830", t195966920830), ("126700205719", t126700205719), ("113860448491", t113860448491), ("212351474126", t212351474126), ("211486284142", t211486284142), ("238539288825", t238539288825), ("230073298386", t230073298386), ("227441642446", t227441642446), ("103206272348", t103206272348), ("95386456814", t95386456814), ("186270808093", t186270808093), ("118191535532", t118191535532), ("180552190171", t180552190171), ("216661698775", t216661698775), ("83055791901", t83055791901), ("105615380550", t105615380550), ("147297845306", t147297845306), ("28006928060", t28006928060), ("52701588192", t52701588192), ("207249637395", t207249637395), ("199200608215", t199200608215), ("127770925589", t127770925589), ("135129025736", t135129025736), ("194949625104", t194949625104), ("190313802481", t190313802481), ("182613472538", t182613472538), ("121582585038", t121582585038), ("182169930819", t182169930819), ("60661713932", t60661713932), ("224680018300", t224680018300), ("155449324866", t155449324866), ("144158557955", t144158557955), ("96407516938", t96407516938), ("18909647056", t18909647056), ("139176081955", t139176081955), ("128394227052", t128394227052), ("250904883332", t250904883332), ("109537739131", t109537739131), ("169371400957", t169371400957), ("202154465934", t202154465934), ("15806819252", t15806819252), ("104351773923", t104351773923), ("98261023404", t98261023404), ("210113251810", t210113251810), ("116080884798", t116080884798), ("136128967410", t136128967410), ("34372176123", t34372176123), ("170782427215", t170782427215), ("245450642887", t245450642887), ("103699420180", t103699420180), ("142041399641", t142041399641), ("120279245231", t120279245231), ("209433473083", t209433473083), ("144731567951", t144731567951), ("135218534957", t135218534957), ("24362730064", t24362730064), ("224962478003", t224962478003), ("240902736110", t240902736110), ("251696495407", t251696495407), ("8332565827", t8332565827), ("120074519419", t120074519419), ("93657835054", t93657835054), ("70023342545", t70023342545), ("215237018681", t215237018681), ("128654189196", t128654189196), ("29635262505", t29635262505), ("51222125776", t51222125776), ("66514811350", t66514811350), ("165331052876", t165331052876), ("125634241970", t125634241970), ("43458636485", t43458636485), ("15293900842", t15293900842), ("31118340219", t31118340219), ("87864610237", t87864610237), ("247802476816", t247802476816), ("177867469382", t177867469382), ("34552395227", t34552395227), ("189365423706", t189365423706), ("93267179362", t93267179362), ("21241242399", t21241242399), ("107159450824", t107159450824), ("208444469082", t208444469082), ("99094226829", t99094226829), ("205120383991", t205120383991), ("34469525277", t34469525277), ("129674608883", t129674608883), ("143863701704", t143863701704), ("2457515115", t2457515115), ("73142613316", t73142613316), ("39102870782", t39102870782), ("189718207466", t189718207466), ("45659588418", t45659588418), ("155838748228", t155838748228), ("163902294554", t163902294554), ("155697230122", t155697230122), ("206180970700", t206180970700), ("153414258587", t153414258587), ("151900278591", t151900278591), ("203083441532", t203083441532), ("119559217589", t119559217589), ("213523389128", t213523389128), ("32345090522", t32345090522), ("220796296707", t220796296707), ("247130363001", t247130363001), ("199640295300", t199640295300), ("10356760764", t10356760764), ("84689232090", t84689232090), ("167828282169", t167828282169), ("57080496645", t57080496645), ("138200609784", t138200609784), ("218943750503", t218943750503), ("114241299799", t114241299799), ("249744728362", t249744728362), ("215182233720", t215182233720), ("32794566830", t32794566830), ("159869415516", t159869415516), ("161675749680", t161675749680), ("11791965047", t11791965047), ("148654087307", t148654087307), ("82871836190", t82871836190), ("34082929980", t34082929980), ("100536039457", t100536039457), ("14335870163", t14335870163), ("69982909226", t69982909226), ("235206442572", t235206442572), ("95653008789", t95653008789), ("234875406416", t234875406416), ("201558987883", t201558987883), ("68285849590", t68285849590), ("201843411127", t201843411127), ("119368198530", t119368198530), ("99616756837", t99616756837), ("80894294056", t80894294056), ("211566906925", t211566906925), ("150397346479", t150397346479), ("118841024802", t118841024802), ("96944212495", t96944212495), ("153393823657", t153393823657), ("135113768992", t135113768992), ("227748973039", t227748973039), ("131863321179", t131863321179), ("207710175290", t207710175290), ("103572230249", t103572230249), ("33461137352", t33461137352), ("50386106164", t50386106164), ("223795397921", t223795397921), ("103773894310", t103773894310), ("10294641528", t10294641528), ("211202410018", t211202410018), ("161169406084", t161169406084), ("164118962304", t164118962304), ("231915053919", t231915053919), ("167623491354", t167623491354), ("108021470283", t108021470283), ("225780368738", t225780368738), ("119822794938", t119822794938), ("177139074557", t177139074557), ("26351628975", t26351628975), ("67978455430", t67978455430), ("9883991306", t9883991306), ("75330736899", t75330736899), ("238138683456", t238138683456), ("149438122187", t149438122187), ("169726202209", t169726202209), ("159155890289", t159155890289), ("115126142634", t115126142634), ("21830948200", t21830948200), ("131235168653", t131235168653), ("195199855441", t195199855441), ("218088675456", t218088675456), ("12052651595", t12052651595), ("124346922881", t124346922881), ("149435261210", t149435261210), ("206134563629", t206134563629), ("62059307362", t62059307362), ("178064838768", t178064838768), ("125251448736", t125251448736), ("48166165766", t48166165766), ("75583744203", t75583744203), ("11799365755", t11799365755), ("59408556784", t59408556784), ("26407840449", t26407840449), ("81829394513", t81829394513), ("108156489459", t108156489459), ("107096839627", t107096839627), ("91185198256", t91185198256), ("206983657748", t206983657748), ("24522692989", t24522692989), ("2757485004", t2757485004), ("143898391447", t143898391447), ("106829615757", t106829615757), ("64553506434", t64553506434), ("201829675557", t201829675557), ("17584252653", t17584252653), ("103049949196", t103049949196), ("227049081516", t227049081516), ("248989633715", t248989633715), ("30389300048", t30389300048), ("157114107233", t157114107233), ("150534658862", t150534658862), ("211931583471", t211931583471), ("157797184794", t157797184794), ("225385567504", t225385567504), ("20525292626", t20525292626), ("85838002161", t85838002161), ("63780392795", t63780392795), ("162594631030", t162594631030), ("205031032033", t205031032033), ("44311028148", t44311028148), ("16606835581", t16606835581), ("212497062222", t212497062222), ("131926538004", t131926538004), ("208474118447", t208474118447), ("20942233668", t20942233668), ("213340346296", t213340346296), ("67870640924", t67870640924), ("240612114340", t240612114340), ("12055501106", t12055501106), ("152735971380", t152735971380), ("164769867395", t164769867395), ("187762845014", t187762845014), ("43203292310", t43203292310), ("61113718086", t61113718086), ("85185357759", t85185357759), ("221642761094", t221642761094), ("182459094914", t182459094914), ("125288625342", t125288625342), ("65887846355", t65887846355), ("113535394513", t113535394513), ("176438347451", t176438347451), ("150834109178", t150834109178), ("229186714352", t229186714352), ("89689083992", t89689083992), ("113586916220", t113586916220), ("33133237057", t33133237057), ("159707215674", t159707215674), ("204869251998", t204869251998), ("10327436083", t10327436083), ("5877308286", t5877308286), ("43294392725", t43294392725), ("99420618891", t99420618891), ("126416502686", t126416502686), ("59534542075", t59534542075), ("141508359990", t141508359990), ("194475628294", t194475628294), ("118374966151", t118374966151), ("47656451975", t47656451975), ("158495418174", t158495418174), ("171328238335", t171328238335), ("16986736888", t16986736888), ("245621749109", t245621749109), ("162326456513", t162326456513), ("169975399370", t169975399370), ("74135224952", t74135224952), ("102273823769", t102273823769), ("120890775388", t120890775388), ("62586200165", t62586200165), ("15608692641", t15608692641), ("32035687009", t32035687009), ("23873735141", t23873735141), ("113712638052", t113712638052), ("163349701747", t163349701747), ("142637803518", t142637803518), ("100414090850", t100414090850), ("175918863322", t175918863322), ("185374424990", t185374424990), ("76214963351", t76214963351), ("71524073242", t71524073242), ("58211170094", t58211170094), ("71594162946", t71594162946), ("109941103541", t109941103541), ("105582821738", t105582821738), ("135058926737", t135058926737), ("77253061528", t77253061528), ("232135951716", t232135951716), ("30633095151", t30633095151), ("158802651414", t158802651414), ("121444100512", t121444100512), ("74262159663", t74262159663), ("145414627149", t145414627149), ("182115367206", t182115367206), ("158968829505", t158968829505), ("229539714292", t229539714292), ("36949233439", t36949233439), ("53434030211", t53434030211), ("43345982389", t43345982389), ("82072133889", t82072133889), ("131728773107", t131728773107), ("235921453124", t235921453124), ("133668458800", t133668458800), ("189690818984", t189690818984), ("170730591020", t170730591020), ("93707188364", t93707188364), ("98304487583", t98304487583), ("46122798260", t46122798260), ("29390367462", t29390367462), ("77454901584", t77454901584), ("247152672618", t247152672618), ("217305234403", t217305234403), ("47926490793", t47926490793), ("40124106623", t40124106623), ("205814967193", t205814967193), ("111261201750", t111261201750), ("133663871154", t133663871154), ("222331490807", t222331490807), ("25843054493", t25843054493), ("220280950581", t220280950581), ("240922261950", t240922261950), ("28186909322", t28186909322), ("77177675465", t77177675465), ("186286977681", t186286977681), ("9290908173", t9290908173), ("243834939443", t243834939443), ("149861801684", t149861801684), ("204182643999", t204182643999), ("193481247960", t193481247960), ("87297599446", t87297599446), ("184451503950", t184451503950), ("38251440127", t38251440127), ("78273763440", t78273763440), ("155151082767", t155151082767), ("70856127867", t70856127867), ("12455295246", t12455295246), ("151854702353", t151854702353), ("43229898957", t43229898957), ("111714420987", t111714420987), ("187425312349", t187425312349), ("194852290699", t194852290699), ("181446331627", t181446331627), ("131061498271", t131061498271), ("175709173491", t175709173491), ("183222769731", t183222769731), ("45199786119", t45199786119), ("39599353438", t39599353438), ("242652038506", t242652038506)]

theorem allTrees_length : allTrees.length = 462 := rfl

theorem t229367313231_counts : t229367313231.countTerminals = 13 ∧ t229367313231.countInfeasible = 0 := by decide
theorem t46026013883_counts : t46026013883.countTerminals = 5 ∧ t46026013883.countInfeasible = 0 := by decide
theorem t149036738197_counts : t149036738197.countTerminals = 25 ∧ t149036738197.countInfeasible = 0 := by decide

#print axioms allTrees_length
#print axioms t229367313231_counts
#print axioms t46026013883_counts
#print axioms t149036738197_counts

end Kepler.Text.LP.M25.Trees
