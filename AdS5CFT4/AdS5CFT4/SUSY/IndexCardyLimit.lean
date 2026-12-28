import AdS5CFT4.SUSY.IndexCardyBound
import Mathlib.Analysis.Complex.RealDeriv
/-! # Cardy limit before the gauge integral, with all windings
Angular velocities may be complex. For finite gauge rank positive real
damping gives a uniform summable majorant ~ n⁻³, including moving gauge
holonomies. The logarithm is the branch defined by the absolutely convergent
plethystic series. Dominance of a holonomy chamber in the final *oscillatory*
gauge integral is not asserted. -/
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.IndexCardy
open OneLetter
def damp(w:ℂ)(t:ℝ):=Complex.exp (-(t:ℂ)*w)
theorem damp0(w:ℂ):damp w 0=1:=by simp [damp]
theorem norm_damp(w:ℂ)(t:ℝ):‖damp w t‖=Real.exp (-t*w.re):=by simp [damp,Complex.norm_exp,Complex.mul_re]
theorem winding(w:ℂ)(t:ℝ)(n:ℕ):damp w (t*n)=(damp w t)^n:=by
  unfold damp;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
theorem slope(w:ℂ):Tendsto (fun t:ℝ↦(1-damp w t)/(t:ℂ)) (𝓝[>] 0) (𝓝 w):=by
  have D:HasDerivAt (fun t:ℂ↦1-Complex.exp (-t*w)) w 0:=by
    convert ((((hasDerivAt_id (0:ℂ)).neg.mul_const w).cexp).const_sub 1) using 1 <;>simp
  have H:=D.comp_ofReal.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simpa [damp,Complex.real_smul,div_eq_mul_inv,mul_comm] using H
def species(μ z:Fin 3→ℂ)(n:ℕ)(t:ℝ)(i:Fin 3):=z i^n*damp (μ i) t
def g(v w:ℂ)(μ z:Fin 3→ℂ)(n:ℕ)(t:ℝ):=f (damp v t) (damp w t) (species μ z n t)
def head(z:Fin 3→ℂ)(n:ℕ):= -(1-z 0^n)*(1-z 1^n)*(1-z 2^n)
theorem limit0(v w:ℂ)(V:v≠0)(W:w≠0)(μ z:Fin 3→ℂ)(n:ℕ)(bal:z 0*z 1*z 2=1):
    Tendsto (fun t:ℝ↦(t:ℂ)^2*g v w μ z n t) (𝓝[>] 0) (𝓝 (head z n/(v*w))):=by
  let num:=fun t:ℝ↦numer (damp v t) (damp w t) (species μ z n t)
  have N:Continuous num:=by dsimp [num,numer,species,damp,pair];simp only [Fin.sum_univ_three];fun_prop
  have B:z 0^n*z 1^n*z 2^n=1:=by rw [←mul_pow,←mul_pow,bal,one_pow]
  have Z:num 0=head z n:=by simp [num,numer,species,damp0,Fin.sum_univ_three,pair,head];linear_combination (norm:=ring_nf) -B
  have H:Tendsto num (𝓝[>] (0:ℝ)) (𝓝 (num 0)):=(N.continuousAt.tendsto (x:=0)).mono_left nhdsWithin_le_nhds
  rw [Z] at H
  have G:=H.div ((slope v).mul (slope w)) (mul_ne_zero V W)
  convert! G using 1
  ext t;simp [num,g,f,div_eq_mul_inv,mul_inv_rev];ring
def L(v w:ℂ)(μ z:Fin 3→ℂ)(X:ℝ→ℕ→ℂ)(β:ℝ):ℂ:=
  ∑' n:ℕ,g v w μ z n (β*n)*X β n/(n:ℂ)
theorem all_windings {v w:ℂ}{μ z:Fin 3→ℂ}{d M:ℝ}(dpos:0<d)(MV:d≤v.re)(MW:d≤w.re)(Dm:∀i,d≤(μ i).re)
    (unit:∀i,‖z i‖=1)(bal:z 0*z 1*z 2=1)(X:ℝ→ℕ→ℂ)(X0:ℕ→ℂ)
    (bound:∀β>0,∀n,‖X β n‖≤M)(lims:∀n,Tendsto (fun β↦X β n) (𝓝[>] 0) (𝓝 (X0 n))):
    Tendsto (fun β:ℝ↦(β:ℂ)^2*L v w μ z X β) (𝓝[>] 0)
      (𝓝 (∑'n:ℕ,head z n/(v*w)*X0 n/(n:ℂ)^3)):=by
  have HV:v≠0:=by intro h;rw [h] at MV;simpa using (lt_of_lt_of_le dpos MV)
  have HW:w≠0:=by intro h;rw [h] at MW;simpa using (lt_of_lt_of_le dpos MW)
  have M0:0≤M:=(norm_nonneg _).trans (bound 1 one_pos 1)
  let F:=fun (β:ℝ)(n:ℕ)↦((β*n:ℝ):ℂ)^2*g v w μ z n (β*n)*X β n/(n:ℂ)^3
  have lim(n:ℕ):Tendsto (fun β↦F β n) (𝓝[>] 0) (𝓝 (head z n/(v*w)*X0 n/(n:ℂ)^3)):=by
    rcases n with _|n
    · simp [F]
    have h:0<(n.succ:ℝ):=by positivity
    have A:Tendsto (fun β:ℝ↦β*(n.succ:ℝ)) (𝓝[>] 0) (𝓝[>] 0):=by
      apply tendsto_nhdsWithin_iff.mpr
      have C:Continuous (fun β:ℝ=>β*(n.succ:ℝ)):=by fun_prop
      have Hc:Tendsto (fun β:ℝ=>β*(n.succ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (0*(n.succ:ℝ))):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ⟨by simpa using Hc,?_⟩
      filter_upwards [self_mem_nhdsWithin] with β H;exact mul_pos H h
    exact ((((limit0 v w HV HW μ z _ bal).comp A).mul (lims _)).div_const _)
  have major:Summable (fun n:ℕ↦10/d^2*M*(1/(n:ℝ)^3)):= (Real.summable_one_div_nat_pow.mpr (by decide : 1<3)).mul_left _
  have B:∀ᶠ β in 𝓝[>] (0:ℝ),∀n,‖F β n‖≤10/d^2*M*(1/(n:ℝ)^3):=by
    filter_upwards [self_mem_nhdsWithin] with β hb n
    rcases n with _|n
    · simp [F]
    let t:=β*(n.succ:ℝ)
    have H:0<t:=mul_pos hb (by positivity)
    have D(c:ℂ)(h:d≤c.re):‖damp c t‖≤Real.exp (-(d*t)):=by rw [norm_damp,Real.exp_le_exp];nlinarith [mul_nonneg H.le (sub_nonneg.mpr h)]
    have S(i:Fin 3):‖species μ z n.succ t i‖≤Real.exp (-(d*t)):=by simp only [species,norm_mul,norm_pow,unit,one_pow,one_mul];exact D _ (Dm i)
    have G:= fBound d t dpos H _ _ _ (D v MV) (D w MW) S
    change t^2*‖g v w μ z n.succ t‖≤_ at G
    change ‖(t:ℂ)^2*g v w μ z n.succ t*X β n.succ/(n.succ:ℂ)^3‖≤_
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H,Complex.norm_natCast]
    rw [←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul G (bound _ hb _) (norm_nonneg _) (by positivity)) (by positivity)
  have T:=tendsto_tsum_of_dominated_convergence major lim B
  convert! T using 1
  ext β;unfold L;rw [←tsum_mul_left];apply tsum_congr;intro n
  by_cases h:n=0
  · simp [h,F]
  · unfold F;push_cast;field_simp [Nat.cast_ne_zero.mpr h] <;>ring
#print axioms all_windings
end AdS5CFT4.SUSY.IndexCardy
