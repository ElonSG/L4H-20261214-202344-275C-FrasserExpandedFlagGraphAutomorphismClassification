-- trureturing-ref: a5d293b4afa09518582f059f4c4d38be265dcee4
import Target
import D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms

open D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms

theorem wishpool_solution : wishpool_target_prop := by
  intro P B v k K I hk hK design
  have triples : ThreePoints I := by
    intro b
    obtain ⟨e⟩ := design.2.2.2.1 b
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    let l : Fin k := ⟨2, by omega⟩
    refine ⟨(e i).val, (e j).val, (e l).val, (e i).property, (e j).property,
      (e l).property, ?_, ?_, ?_⟩
    all_goals
      intro h
      have := congrArg Fin.val (e.injective (Subtype.ext h))
      simp [i, j, l] at this
  let data : FrasserAutData I K ≃ AutomorphismData I K :=
    { toFun := fun d => ⟨⟨d.incidence.point, d.incidence.block, d.incidence.preserves⟩, d.coordinate⟩
      invFun := fun d => ⟨⟨d.incidence.point, d.incidence.block, d.incidence.preserves⟩, d.coordinate⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor
  · intro a
    obtain ⟨d, hd, unique⟩ := classification triples hK a
    refine ⟨data.symm d, hd, ?_⟩
    intro e he
    exact data.injective (unique (data e) he)
  · intro first second
    exact AutomorphismData.lift_comp (data first) (data second)
