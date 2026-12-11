# Finite statistical basins for circle flows

This project verifies the identity-flow counterexample and supporting basin-coverage and averaging lemmas. The accompanying note proves the circle classification and the oscillatory example in conventional mathematical text.

With Elan installed, run:

    lake exe cache get
    lake build

The toolchain is Lean v4.22.0 and mathlib v4.22.0 is pinned by the manifest. The named theorem on the quotient circle is Palis.unitCircle_identityFlow_noFiniteFullMeasureBasinCover. The checked declarations use propext, Classical.choice and Quot.sound. Their audits are included in the source files.

This is an AI-assisted expository formalization. MIT-licensed mathlib is an external dependency. The submitted original text and attachments are made available under CC BY 4.0 through the journal.
