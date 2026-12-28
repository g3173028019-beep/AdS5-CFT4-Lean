import AdS5CFT4.SUSY.SU2HolomorphicCompactSpectrum

/-! Bind the complete Pauli-chart trace space to the
original tracial finite-color matrix operators before
traceless projection. This applies to every word and
multi-trace combination, not only the explicit highest
generators. The actual rank-two full trace spectrum then
uses the same original H that was independently checked
in the Pauli derivative chart. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Matrix Finset Set
open scoped BigOperators Matrix

abbrev RawMat:=Matrix (Fin 2) (Fin 2) (Ambient (Fin 3))

def rawWord(w:List (Fin 3)):RawMat:=(w.map (HolomorphicFterm.letter (F:=Fin 3) (ι:=Fin 2))).prod

def rawMulti(w:List (List (Fin 3))):Ambient (Fin 3):=(w.map (fun v=>(rawWord v).trace)).prod

theorem actual_word_read(w:List (Fin 3)):
    (rawWord w).map pauliRead=actualWord w:=by
  induction w with
  |nil=>
    unfold rawWord actualWord
    simp [Matrix.map_one]
  |cons i w ih=>
    change (HolomorphicFterm.letter i*rawWord w).map pauliRead=actualLetter i*actualWord w
    rw [Matrix.map_mul,actual_letter_read,ih]

theorem actual_multi_read(w:List (List (Fin 3))):pauliRead (rawMulti w)=actualMultiTrace w:=by
  induction w with
  |nil=>simp [rawMulti,actualMultiTrace]
  |cons x w ih=>
    change pauliRead ((rawWord x).trace*rawMulti w)=(actualWord x).trace*actualMultiTrace w
    rw [map_mul,AddMonoidHom.map_trace,actual_word_read,ih]

theorem actual_projected_multi(w:List (List (Fin 3))):
    HolomorphicTraceless.P (rawMulti w)=pauliEmbed (actualMultiTrace w):=by
  rw [←actual_embed_read_projection,actual_multi_read]

def rawTraceSpace(n:ℕ):Submodule ℂ (Ambient (Fin 3)):=
  Submodule.span ℂ {p|∃w:List (List (Fin 3)),multiLength w=n∧p=HolomorphicTraceless.P (rawMulti w)}

theorem actual_trace_image(n:ℕ):
    (actualTraceSpace n).map pauliEmbed.toLinearMap=rawTraceSpace n:=by
  unfold actualTraceSpace rawTraceSpace
  rw [Submodule.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨q,⟨w,W,rfl⟩,E⟩
    exact ⟨w,W,E.symm.trans (actual_projected_multi w).symm⟩
  · rintro ⟨w,W,rfl⟩
    exact ⟨actualMultiTrace w,⟨w,W,rfl⟩,(actual_projected_multi w).symm⟩

theorem actual_all_projected_trace_spectrum(R:CompactHighestWeightRead)(n:ℕ)
    (p:Ambient (Fin 3))(P:p∈rawTraceSpace n):
    ∃!x:((i:ModuleIndex n)→familyModule n i),
      p=∑i:ModuleIndex n,pauliEmbed (x i).val ∧
      HolomorphicFterm.H p=∑i:ModuleIndex n,C (familyEnergy n i)*pauliEmbed (x i).val:=by
  rw [←actual_trace_image] at P
  obtain ⟨v,V,E⟩:=P
  obtain ⟨x,⟨X,H⟩,U⟩:=actual_compact_spectrum R n ⟨v,V⟩
  have W:p=pauliEmbed v:=E.symm
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · rw [W,←show (familyJoin n x).val=v from congrArg Subtype.val X,family_join_read,map_sum]
  · rw [W]
    exact H
  · intro y Y
    have J:pauliEmbed (familyJoin n y).val=p:=by
      rw [family_join_read,map_sum,←Y.1]
    have K:(familyJoin n y).val=v:=by
      have M:=congrArg pauliRead (J.trans W)
      simpa only [pauli_read_embed] using M
    exact (actual_family_bijective R n).1 ((Subtype.ext K).trans X.symm)

#print axioms actual_multi_read
#print axioms actual_trace_image
#print axioms actual_all_projected_trace_spectrum
end AdS5CFT4.SUSY.SU2Holomorphic
