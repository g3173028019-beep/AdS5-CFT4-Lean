import AdS5CFT4.Perturbative.QSCSmallSpinExteriorRoot
import Mathlib.Analysis.PSeries
/-! Actual selected first-spin correction mu13 of twist two:
the physical exterior-root inverse-square remainder has a
convergent upper-half-plane i-shift inverse. This verifies
one component of the original first correction difference
equation of 1402.0871 §4, not the full coupled P correction,
global analytic gluing or curvature function. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Filter

def tail13(g:ℝ)(u:ℂ)(n:ℕ):ℂ:=((exterior g (u+(n:ℂ)*I))⁻¹)^2
def series13(g:ℝ)(u:ℂ):ℂ:=∑'n,tail13 g u n

theorem tail13_bound(g:ℝ)(u:ℂ)(G:0<g)(U:1≤u.im)(n:ℕ):
    ‖tail13 g u n‖≤(4*g^2)/((n:ℝ)+1)^2:=by
  have A: (u+(n:ℂ)*I).im=u.im+n:=by simp [Complex.add_im,Complex.mul_im]
  have P:0<(u+(n:ℂ)*I).im:=by rw [A];positivity [lt_of_lt_of_le zero_lt_one U]
  have B:((n:ℝ)+1)≤(u+(n:ℂ)*I).im:=by rw [A];linarith
  have C:=exterior_inv_bound g (u+(n:ℂ)*I) G P
  have D:‖(exterior g (u+(n:ℂ)*I))⁻¹‖≤2*g/((n:ℝ)+1):=
    C.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) B)
  unfold tail13
  rw [norm_pow]
  calc
    _≤(2*g/((n:ℝ)+1))^2:=pow_le_pow_left₀ (norm_nonneg _) D _
    _=_:=by rw [div_pow,mul_pow];norm_num

theorem tail13_summable(g:ℝ)(u:ℂ)(G:0<g)(U:1≤u.im):Summable (tail13 g u):=by
  have A:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  have B:Summable (fun n:ℕ=>(4*g^2)/((n:ℝ)+1)^2):=by
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using
      (((summable_nat_add_iff 1).2 A).mul_left (4*g^2))
  exact (B.of_nonneg_of_le (fun _=>norm_nonneg _) (tail13_bound g u G U)).of_norm

theorem series13_shift(g:ℝ)(u:ℂ)(G:0<g)(U:1≤u.im):
    series13 g (u+I)-series13 g u= -((exterior g u)⁻¹)^2:=by
  have A:∀n:ℕ,tail13 g u (n+1)=tail13 g (u+I) n:=by
    intro n
    unfold tail13
    congr 3
    push_cast
    ring
  unfold series13
  have H:tail13 g u 0=((exterior g u)⁻¹)^2:=by simp [tail13]
  rw [(tail13_summable g u G U).tsum_eq_zero_add,H]
  simp_rw [A]
  ring

def poly13(g:ℝ)(u:ℂ):ℂ:=
  let y:= -I*u;
  -y*(y-1)*(2*y-1)/(6*(g:ℂ)^2)-2*y

theorem poly13_shift(g:ℝ)(u:ℂ)(G:0<g):
    poly13 g (u+I)-poly13 g u=(u/(g:ℂ))^2-2:=by
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  unfold poly13
  dsimp only
  have E: -I*(u+I)= -I*u+1:=by
    rw [mul_add,show (-I)*I=1 by rw [neg_mul,I_mul_I,neg_neg]]
  rw [E]
  field_simp [N]
  ring_nf <;>simp [I_sq] <;>ring

def firstMu13(g:ℝ)(ε u:ℂ):ℂ:=ε^2*(poly13 g u+2*series13 g u)

theorem actual_mu13_discontinuity(c:ℝ)(ε z:ℂ)(Z:z≠0):
    Pone 1 ε z*Pthree 1 ε z⁻¹-Pthree 1 ε z*Pone 1 ε z⁻¹=
      ε^2*(z^2-(z⁻¹)^2):=by
  unfold Pone Pthree
  simp only [pow_one,inv_inv]
  ring

theorem exterior_source(g:ℝ)(u:ℂ)(G:0<g)(U:0<u.im):
    exterior g u^2-((exterior g u)⁻¹)^2=(u/(g:ℂ))^2-2-2*((exterior g u)⁻¹)^2:=by
  obtain ⟨N,E⟩:=exterior_spec g u G U
  have Z:exterior g u≠0:=norm_pos_iff.mp (lt_trans zero_lt_one N)
  have Gn:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have H:u/(g:ℂ)=exterior g u+(exterior g u)⁻¹:=by
    calc
      _=uniformU g (exterior g u)/(g:ℂ):=by rw [E]
      _=_:=by unfold uniformU;field_simp [Gn]
  rw [H]
  field_simp [Z]
  ring

theorem actual_mu13_shift(g:ℝ)(ε u:ℂ)(G:0<g)(U:1≤u.im):
    firstMu13 g ε (u+I)-firstMu13 g ε u=
      Pone 1 ε (exterior g u)*Pthree 1 ε (exterior g u)⁻¹-
      Pthree 1 ε (exterior g u)*Pone 1 ε (exterior g u)⁻¹:=by
  have U0:0<u.im:=lt_of_lt_of_le zero_lt_one U
  have Z:exterior g u≠0:=norm_pos_iff.mp (lt_trans zero_lt_one (exterior_spec g u G U0).1)
  rw [actual_mu13_discontinuity (2*Real.pi*g) ε _ Z,exterior_source g u G U0]
  unfold firstMu13
  rw [show ε^2*(poly13 g (u+I)+2*series13 g (u+I))-ε^2*(poly13 g u+2*series13 g u)=
    ε^2*((poly13 g (u+I)-poly13 g u)+2*(series13 g (u+I)-series13 g u)) by ring,
    poly13_shift g u G,series13_shift g u G U]
  ring

#print axioms tail13_summable
#print axioms actual_mu13_shift
end AdS5CFT4.Perturbative.QSC.SmallSpin
