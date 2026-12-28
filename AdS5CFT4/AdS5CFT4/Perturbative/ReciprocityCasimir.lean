import AdS5CFT4.Perturbative.ReciprocityTail
import AdS5CFT4.Perturbative.SL2LightRay

/-! # Physical twist-two one-loop reciprocity through inverse Casimir squared.
The genuine earlier two-bond light-ray energy is 4 H_S in units lam/(8π²).
For even S this is a physical cyclic scalar trace. The exact finite-spin
estimate uses J²=S(S+1) and proves only even inverse J powers through J⁻⁴,
with a controlled O(J⁻⁶) error rather than a formal parity prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Reciprocity
open Real Set
set_option linter.unusedSimpArgs false

def logRem (t:ℝ) := Real.log (1+t)-t+t^2/2
theorem logRem_jet (t:ℝ) (h:0≤t) :
    HasDerivAt logRem (t^2/(1+t)) t := by
  have a:0<1+t:=by linarith
  have J:=(((Real.hasDerivAt_log a.ne').comp t ((hasDerivAt_id t).const_add 1)).sub
    (hasDerivAt_id t)).add (((hasDerivAt_id t).pow 2).div_const 2)
  convert J using 1 <;> (try funext x) <;> simp [logRem,id_eq] <;> field_simp [a.ne'] <;> ring

theorem logRem_bound (t:ℝ) (h:0≤t) : 0≤logRem t ∧ logRem t≤t^3/3 := by
  have M: MonotoneOn logRem (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx=>(logRem_jet x hx).continuousAt.continuousWithinAt
    · exact fun x hx=>(logRem_jet x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx':0≤x:=interior_subset hx
      rw [(logRem_jet x hx').deriv]
      positivity
  let f:=fun x:ℝ=>x^3/3-logRem x
  have J (x:ℝ) (hx:0≤x) : HasDerivAt f (x^2-x^2/(1+x)) x:=by
    convert (((hasDerivAt_id x).pow 3).div_const 3).sub (logRem_jet x hx) using 1 <;>
      (try funext q) <;> simp [f] <;> ring
  have N:MonotoneOn f (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx=>(J x hx).continuousAt.continuousWithinAt
    · exact fun x hx=>(J x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx':0≤x:=interior_subset hx
      rw [(J x hx').deriv,sub_nonneg]
      apply (div_le_iff₀ (by linarith :0<1+x)).mpr
      nlinarith [mul_nonneg (sq_nonneg x) hx']
  have a:=M (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) h h
  have b:=N (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) h h
  simp [logRem] at a
  simp [f,logRem] at b
  exact ⟨by unfold logRem;linarith [a],by unfold logRem;linarith [b]⟩

def casimir (n:ℕ) : ℝ := (n:ℝ)*((n:ℝ)+1)
def rationalErr (C:ℝ) :=
  1/(24*(C+1/4))-7/(960*(C+1/4)^2)+(1/(4*C))/2-(1/(4*C))^2/4-
    1/(6*C)+1/(30*C^2)

theorem rational_err (C:ℝ) (h:0<C) :
    rationalErr C=(96*C+17)/(960*C^2*(4*C+1)^2) := by
  unfold rationalErr
  field_simp [h.ne',show C+1/4≠0 by positivity,show 4*C+1≠0 by positivity]
  ring

theorem rational_bound (C:ℝ) (h:0<C) : 0≤rationalErr C ∧ rationalErr C≤(1/2)/C^3 := by
  rw [rational_err C h]
  refine ⟨by positivity,?_⟩
  have D:0<960*C^2*(4*C+1)^2:=by positivity
  apply (div_le_div_iff₀ D (by positivity)).mpr
  have E : (96*C+17)*C≤(1/2)*960*(4*C+1)^2:=by nlinarith [sq_nonneg C]
  nlinarith [mul_le_mul_of_nonneg_right E (sq_nonneg C)]

theorem j_square (n:ℕ) : j n^2=casimir n+1/4 := by unfold j casimir;ring

theorem casimir_pos (n:ℕ) (h:0<n) : 0<casimir n:=by
  have N:(0:ℝ)<n:=by exact_mod_cast h
  unfold casimir;positivity

theorem log_casimir (n:ℕ) (h:0<n) :
    Real.log (j n)=(1/2)*Real.log (casimir n)+(1/2)*Real.log (1+1/(4*casimir n)) := by
  have C:=casimir_pos n h
  have E:j n^2=casimir n*(1+1/(4*casimir n)):=by rw [j_square];field_simp [C.ne'] <;> ring
  have H:=congrArg Real.log E
  rw [Real.log_pow,Real.log_mul C.ne' (by positivity)] at H
  push_cast at H
  linarith

def casimirError (n:ℕ) :=
  (harmonic n:ℝ)-Real.eulerMascheroniConstant-(1/2)*Real.log (casimir n)-
    1/(6*casimir n)+1/(30*casimir n^2)

theorem casimir_error_bound (n:ℕ) (hn:0<n) :
    0≤casimirError n ∧ casimirError n≤2/casimir n^3 := by
  have C:=casimir_pos n hn
  have jp:0<j n:=by unfold j;positivity
  have E:casimirError n=residual n+(1/2)*logRem (1/(4*casimir n))+rationalErr (casimir n) := by
    unfold casimirError residual centered approx logRem rationalErr
    rw [j_square,show j n^4=(casimir n+1/4)^2 by rw [←j_square];ring,log_casimir n hn]
    ring
  have A:=centered_bound n
  have a:0≤residual n ∧ residual n≤1/casimir n^3:=by
    refine ⟨A.1,A.2.trans ?_⟩
    rw [show j n^6=(casimir n+1/4)^3 by rw [←j_square];ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ C.le (by linarith) _)
  have B:=logRem_bound (1/(4*casimir n)) (by positivity)
  have b:(1/2)*logRem (1/(4*casimir n))≤1/(384*casimir n^3) := by
    calc
      _≤(1/2)*((1/(4*casimir n))^3/3):=mul_le_mul_of_nonneg_left B.2 (by norm_num)
      _=_:=by field_simp [C.ne'] <;> ring
  have R:=rational_bound _ C
  rw [E]
  refine ⟨by positivity [a.1,B.1,R.1],?_⟩
  calc
    _≤1/casimir n^3+1/(384*casimir n^3)+(1/2)/casimir n^3:=by linarith [a.2,b,R.2]
    _≤2/casimir n^3:=by
      rw [show 1/casimir n^3+1/(384*casimir n^3)+(1/2)/casimir n^3=(1+1/384+1/2)/casimir n^3 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

-- Physical anomalous dimension in the exact cyclic even-spin scalar channel.
def physicsError (lam : ℝ) (S:ℕ) :=
  SL2.oneLoop lam S-lam/(2*π^2)*(Real.eulerMascheroniConstant+(1/2)*Real.log (casimir S)+
    1/(6*casimir S)-1/(30*casimir S^2))

theorem physical_bound (lam:ℝ) (hlam:0≤lam) (n:ℕ) (hn:0<n) :
    0≤physicsError lam (2*n) ∧ physicsError lam (2*n)≤lam/(π^2*casimir (2*n)^3) := by
  have B:=casimir_error_bound (2*n) (by omega)
  have E:physicsError lam (2*n)=lam/(2*π^2)*casimirError (2*n):=by
    unfold physicsError SL2.oneLoop casimirError
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [E]
  refine ⟨mul_nonneg (by positivity) B.1,?_⟩
  exact (mul_le_mul_of_nonneg_left B.2 (by positivity)).trans_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

end AdS5CFT4.Perturbative.Reciprocity
#print axioms AdS5CFT4.Perturbative.Reciprocity.casimir_error_bound
#print axioms AdS5CFT4.Perturbative.Reciprocity.physical_bound
