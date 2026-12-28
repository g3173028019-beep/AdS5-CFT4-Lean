import AdS5CFT4.SUSY.HarmonicPairWords
/-! Actual existing cut word center constraints agree with the
real Fock projection, even if a word itself vanishes by CAR. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical TensorProduct
open AdS5CFT4.Perturbative.HarmonicCut

private lemma filter_eig {M I : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis I ℂ M) (d : I→ℂ) (f : ℂ→ℂ) (v : M) (z : ℂ)
    (h : diagOp b d v=z • v) :
    diagOp b (f∘d) v=f z • v := by
  apply b.repr.injective
  ext j
  rw [diag_coord,map_smul,Finsupp.smul_apply,smul_eq_mul]
  have H := congrArg (fun x=>b.repr x j) h
  rw [diag_coord,map_smul,Finsupp.smul_apply,smul_eq_mul] at H
  by_cases hc:d j=z
  · simp [hc]
  · have hv:b.repr v j=0 := by
      have E:(d j-z)*b.repr v j=0:=by rw [sub_mul,H,sub_self]
      exact (mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr hc)
    simp [hv]

def legCharge (s : Bool) (x : Leg) : ℤ := if s=x.1 then charge x.2 else 0
lemma word_charge_cons (s : Bool) (x : Leg) (xs : List Leg) :
    siteCharge s (x::xs)=legCharge s x+siteCharge s xs := by
  obtain ⟨p,a⟩:=x
  cases p <;> cases s <;> simp [siteCharge,legCharge]

lemma actual_leg_phase (s : Bool) (x : Leg) :
    centerPhase 2 s*createOp x=(2:ℂ)^legCharge s x • (createOp x*centerPhase 2 s) := by
  obtain ⟨p,i⟩:=x
  cases i with
  | a i =>
    have E:=phase_BC (bPhase 2 s) (fPhase 2 s) p (.inl i)
    cases s <;> cases p <;> simpa [createOp,centerPhase,bPhase,siteFactor,legCharge,charge] using E
  | b i =>
    have E:=phase_BC (bPhase 2 s) (fPhase 2 s) p (.inr i)
    cases s <;> cases p <;> simpa [createOp,centerPhase,bPhase,siteFactor,legCharge,charge] using E
  | c i =>
    have E:=phase_FC (bPhase 2 s) (fPhase 2 s) p i
    cases s <;> cases p <;> simpa [createOp,centerPhase,fPhase,siteFactor,legCharge,charge] using E

theorem actual_word_phase (s : Bool) (xs : List Leg) :
    centerPhase 2 s (wordVal xs)=(2:ℂ)^siteCharge s xs • wordVal xs := by
  induction xs with
  | nil => simp [wordVal,siteCharge,vacuum,centerPhase]
  | cons x xs IH =>
    change centerPhase 2 s (createOp x (wordVal xs)) = _
    have H := congrArg (fun L : PairOp=>L (wordVal xs)) (actual_leg_phase s x)
    change centerPhase 2 s (createOp x (wordVal xs)) =
      (2:ℂ)^legCharge s x • createOp x (centerPhase 2 s (wordVal xs)) at H
    rw [H,IH,map_smul,smul_smul,←zpow_add₀ (by norm_num:(2:ℂ)≠0),word_charge_cons]
    rfl

lemma word_single_project (s : Bool) (xs : List Leg) :
    physProject s (wordVal xs)=if siteCharge s xs=2 then wordVal xs else 0 := by
  have H := actual_word_phase s xs
  rw [phase_diag] at H
  have E := filter_eig basis (fun o=>(2:ℂ)^weightExp s o)
    (fun z:ℂ=>if z=4 then 1 else 0) (wordVal xs) ((2:ℂ)^siteCharge s xs) H
  rw [actual_single_filter,E]
  simp only [weight_eq_four_iff]
  by_cases h:siteCharge s xs=2 <;> simp [h]

theorem physical_actual_word (xs : List Leg) :
    HarmonicPair.physical (wordVal xs)=if Perturbative.HarmonicCut.physical xs then wordVal xs else 0 := by
  change physProject false (physProject true (wordVal xs)) = _
  rw [word_single_project]
  by_cases h:siteCharge true xs=2
  · simp [h,word_single_project,Perturbative.HarmonicCut.physical]
  · simp [h,Perturbative.HarmonicCut.physical]

#print axioms actual_word_phase
#print axioms physical_actual_word
end AdS5CFT4.SUSY.HarmonicPair
