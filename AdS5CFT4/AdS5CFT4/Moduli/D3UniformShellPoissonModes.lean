import AdS5CFT4.Moduli.D3UniformShellPoisson
import AdS5CFT4.Moduli.D3UniformShellPhysicalNorm

/-! True nonzero regular reference functions for arbitrary real k;
Poisson formula provides the Bessel branch without singular-endpoint
ansatz. At actual Dirichlet or Neumann zeros the respective odd or
even glued solution is a physical matched candidate. No proof that
all positive spectral parameters are captured or of root counting is
claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Set Filter MeasureTheory Real
open scoped Topology Interval

def refU (ell:ℕ) (k x : ℝ) : ℝ := x^(ell+2)*pWave (ell+2) k x
def refD (ell:ℕ) (k x : ℝ) : ℝ :=
  ((ell:ℝ)+2)*x^(ell+1)*pWave (ell+2) k x+x^(ell+2)*pWaveD (ell+2) k x
def refDD (ell:ℕ) (k x : ℝ) : ℝ :=
  ((ell:ℝ)+2)*((ell:ℝ)+1)*x^ell*pWave (ell+2) k x+
    2*((ell:ℝ)+2)*x^(ell+1)*pWaveD (ell+2) k x+x^(ell+2)*pWaveDD (ell+2) k x

theorem refU_jet (ell:ℕ) (k x:ℝ) : HasDerivAt (refU ell k) (refD ell k x) x := by
  apply (((hasDerivAt_id x).pow (ell+2)).mul (pWave_jet (ell+2) k x)).congr_deriv
  unfold refD
  simp [show ell+2-1=ell+1 by omega,Pi.pow_apply]

theorem refU_second (ell:ℕ) (k x:ℝ) : HasDerivAt (refD ell k) (refDD ell k x) x := by
  have A:=(((hasDerivAt_id x).pow (ell+1)).const_mul ((ell:ℝ)+2)).mul
    (pWave_jet (ell+2) k x)
  have B:=((hasDerivAt_id x).pow (ell+2)).mul (pWave_second (ell+2) k x)
  apply (A.fun_add B).congr_deriv
  unfold refDD
  simp [show ell+2-1=ell+1 by omega,Pi.pow_apply]
  ring

theorem actual_ref_bessel (ell:ℕ) (k x:ℝ) :
    besselOp ell (k^2) x (refU ell k x) (refD ell k x) (refDD ell k x) =0 := by
  have H:=pWave_eq (ell+2) k x
  unfold besselOp refU refD refDD
  simp only [pow_succ,Nat.cast_add,Nat.cast_ofNat] at *
  linear_combination (x^ell*x^3)*H

theorem refU_cont (ell:ℕ) (k:ℝ) : Continuous (refU ell k) :=
  (continuous_id.pow (ell+2)).mul (pWave_cont (ell+2) k)
theorem refD_cont (ell:ℕ) (k:ℝ) : Continuous (refD ell k) :=
  ((continuous_const.mul (continuous_id.pow (ell+1))).mul (pWave_cont (ell+2) k)).add
    ((continuous_id.pow (ell+2)).mul (pWaveD_cont (ell+2) k))

theorem ref_centrifugal_integrable (ell:ℕ) (k:ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ refU ell k x^2/x) volume 0 1 := by
  have E : (fun x : ℝ ↦ refU ell k x^2/x) =
      fun x : ℝ ↦ x^(2*ell+3)*pWave (ell+2) k x^2 := by
    funext x
    unfold refU
    by_cases Z:x=0
    · simp [Z,zero_pow (by omega : ell+2≠0),zero_pow (by omega : 2*ell+3≠0)]
    · rw [mul_pow,←pow_mul,show (ell+2)*2=(2*ell+3)+1 by omega,pow_succ]
      field_simp [Z] <;>ring
  rw [E]
  exact ((continuous_id.pow (2*ell+3)).mul ((pWave_cont (ell+2) k).pow 2)).intervalIntegrable _ _

def reference (ell:ℕ) (k:ℝ) : RegularBessel ell (k^2) where
  u := refU ell k
  du := refD ell k
  ddu := refDD ell k
  value_cont := (refU_cont ell k).continuousOn
  slope_cont := (refD_cont ell k).continuousOn
  first := fun x _ ↦ refU_jet ell k x
  second := fun x _ ↦ refU_second ell k x
  equation := fun x _ ↦ actual_ref_bessel ell k x
  centrifugal_integrable := ref_centrifugal_integrable ell k

theorem reference_nonzero (ell:ℕ) (k:ℝ) :
    ∃ x ∈ Ioo (0:ℝ) 1,(reference ell k).u x≠0 := by
  have C:=pWave_cont (ell+2) k
  have P:=pWave_zero (ell+2) k
  have H : ∀ᶠ x : ℝ in 𝓝[>] 0,0<pWave (ell+2) k x :=
    ((C.continuousAt (x:=0)).eventually_const_lt P).filter_mono nhdsWithin_le_nhds
  have W : ∀ᶠ x : ℝ in 𝓝[>] 0,x∈Ioo 0 1 ∧ (reference ell k).u x≠0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),H] with x hx hp
    exact ⟨hx,mul_ne_zero (pow_ne_zero (ell+2) hx.1.ne') hp.ne'⟩
  exact W.exists

def regularNeg {ell K} (U:RegularBessel ell K) : RegularBessel ell K where
  u := fun x ↦ -U.u x
  du := fun x ↦ -U.du x
  ddu := fun x ↦ -U.ddu x
  value_cont := U.value_cont.neg
  slope_cont := U.slope_cont.neg
  first := fun x hx ↦ (U.first x hx).neg
  second := fun x hx ↦ (U.second x hx).neg
  equation := fun x hx ↦ by
    have E := U.equation x hx
    unfold besselOp at E ⊢
    linear_combination -E
  centrifugal_integrable := by simpa using U.centrifugal_integrable

/-- If the genuine regular reference has a Neumann zero at the shell,
the even candidate matches actual value and radial flux. -/
theorem reference_even_match {R : ℝ} (Rp : 0 < R) (ell : ℕ) (k : ℝ)
    (h : refD ell k 1=0) :
    insideProfile R (reference ell k).u R=exteriorProfile R (reference ell k).u R ∧
    R^5*insideSlope R (reference ell k).u (reference ell k).du R =
      R^5*exteriorSlope R (reference ell k).u (reference ell k).du R := by
  apply (physical_matching Rp _ _ _ _).mpr
  exact ⟨rfl,by simp [reference,h]⟩

/-- If the genuine regular reference has a Dirichlet zero at the
shell, the odd candidate matches actual value and radial flux. -/
theorem reference_odd_match {R : ℝ} (Rp : 0 < R) (ell : ℕ) (k : ℝ)
    (h : refU ell k 1=0) :
    insideProfile R (reference ell k).u R=exteriorProfile R (regularNeg (reference ell k)).u R ∧
    R^5*insideSlope R (reference ell k).u (reference ell k).du R =
      R^5*exteriorSlope R (regularNeg (reference ell k)).u (regularNeg (reference ell k)).du R := by
  apply (physical_matching Rp _ _ _ _).mpr
  exact ⟨by simp [reference,regularNeg,h],by simp [reference,regularNeg]⟩

#print axioms actual_ref_bessel
#print axioms reference_nonzero
#print axioms reference_even_match
#print axioms reference_odd_match
end AdS5CFT4.Moduli.UniformShell
