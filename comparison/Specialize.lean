import comparison.Construct

/-! The chart inputs discharge the hypotheses of the certificate. No
differential equations for the coordinate coefficients are assumed. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Koszul Coordinates Chart
noncomputable section

variable {U : Domain K} {g h : Array₂ U}

abbrev Established (g h : Array₂ U) := PatchSymbols.claim (sumOp _)
  (gram g) (gradient (gram g)) (symbols g h)

theorem on_symbols (laws : Certified) (m : GR.Metric g h) : Established g h := by
  obtain ⟨symm, inv⟩ := (inverse_gram g h).mpr m
  apply PatchSymbols.applyTo _ (axes _) _ (gram h) _ _ laws.patch_symbols
  · exact standard_frame laws _
  · unfold Sym.valid Sym.term
    simp only [all_labels, eq_eval]
    exact symm
  · exact inv
  · unfold SymJet.valid SymJet.term
    simp only [all_labels, eq_eval]
    intro i j k
    change entry₃ (gradient (gram g)) i j k = entry₃ (gradient (gram g)) i k j
    rw [gradient_entry, gradient_entry, m.symm]
  · exact compute_symbols (gram h) (gradient (gram g))

abbrev speed (g h : Array₂ U) := rates (firstJet (symbols g h))

abbrev Extended (g h : Array₂ U) := PatchExtension.claim (axes _)
  (symbols g h) (connection g h) (speed g h)

theorem on_extension (laws : Certified) (g h : Array₂ U) : Extended g h := by
  apply PatchExtension.applyTo (sumOp _) _ _ _ (firstJet (symbols g h)) _ laws.patch_extension
  · exact standard_frame laws _
  · exact compute_extension (symbols g h)
  · exact compute_speed (firstJet (symbols g h))

abbrev neighbors (g h : Array₂ U) := edge (connection g h) (speed g h)

abbrev MeasuredCurvature (g h : Array₂ U) := PatchCurvature.claim
  (connection g h) (speed g h) (neighbors g h) (riemann g h)

theorem on_curvature (laws : Certified) (g h : Array₂ U) : MeasuredCurvature g h := by
  have extension := on_extension laws g h
  exact PatchCurvature.applyTo _ _ _ _ laws.patch_curvature extension.1.1 extension.2
    (compute_edge _ _) (compute_curve _ _)

abbrev TracedCurvature (g h : Array₂ U) :=
  PatchRicci.claim (sumOp _) (riemann g h) (ricci g h)

theorem on_ricci (laws : Certified) (g h : Array₂ U) : TracedCurvature g h := by
  have tensor := (on_curvature laws g h).1.2.2.1
  exact PatchRicci.applyTo _ _ _ _ laws.patch_ricci (standard_frame laws _) tensor
    (compute_ricci _)

abbrev TracedRicci (g h : Array₂ U) :=
  PatchScalar.claim (sumOp _) (axes _) (gram g) (ricci g h) (Chart.trace g h)

theorem on_scalar (laws : Certified) (m : GR.Metric g h) : TracedRicci g h := by
  have inv := ((inverse_gram g h).mpr m).2
  exact PatchScalar.applyTo _ _ _ (gram h) _ _ laws.patch_scalar (standard_frame laws _)
    inv (on_ricci laws g h).1 (compute_scalar _ _)

/-- All five laws concern the same metric, its two KL differentiations,
the resulting infinitesimal square and the two contractions. -/
structure LocalGeometry (g h : Array₂ U) : Prop where
  levi_civita : Established g h
  connection_law : Extended g h
  square : MeasuredCurvature g h
  ricci_law : TracedCurvature g h
  scalar_law : TracedRicci g h

theorem specialize (laws : Certified) (m : GR.Metric g h) : LocalGeometry g h :=
  ⟨on_symbols laws m, on_extension laws g h, on_curvature laws g h,
    on_ricci laws g h, on_scalar laws m⟩

#print axioms specialize
end
end ToposProof.Gravity.Jet
