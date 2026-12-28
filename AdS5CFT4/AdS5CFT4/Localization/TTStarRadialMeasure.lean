import AdS5CFT4.Localization.JanusGaugeFrame
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! # True radial moments of the 4d N=4 S⁴ Gaussian
On the actual tracefree Hermitian space of JanusGaugeFrame,
Tr(A²)=‖u‖² and dimension is N²−1, not N² or N−1.
The supplied localization and massless N=4 cancellation reduce the
supersymmetric sphere theory to this Gaussian; no such reduction
is claimed for a generic interacting mass deformation. The variable
y>0 absorbs a fixed positive convention for the Gaussian coupling.
Literal radial integration, rather than assigning a gamma law by hand.
-/
noncomputable section
open Real MeasureTheory Set Finset Metric
namespace AdS5CFT4.Localization.TTStarRadialMeasure
open JanusGaugeFrame
def d(N:ℕ):ℕ:=N^2-1
def shape(N:ℕ):ℝ:=(d N:ℝ)/2
theorem d_positive{N:ℕ}(H:1<N):0<d N:=by
  unfold d
  have Q:4≤N^2:=Nat.pow_le_pow_left (by omega:2≤N) 2
  omega
theorem shape_positive{N:ℕ}(H:1<N):0<shape N:=by
  unfold shape
  have D:=d_positive H
  positivity
def raw(N k:ℕ)(y:ℝ):ℝ:=∫u:SU N,‖u‖^(2*k)*exp (-y*‖u‖^2)

def angleFactor(N:ℕ):ℝ:=(d N:ℝ)*(volume:Measure (SU N)).real (ball 0 1)
theorem angle_positive{N:ℕ}(H:1<N):0<angleFactor N:=by
  unfold angleFactor
  have D:0<d N:=d_positive H
  have B:0<(volume:Measure (SU N)).real (ball 0 1):=by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  exact mul_pos (by exact_mod_cast D) B

theorem actual_radial{N:ℕ}(H:1<N)(k:ℕ){y:ℝ}(Y:0<y):
    raw N k y=angleFactor N*(y^(-(shape N+k))*(1/2)*Gamma (shape N+k)):=by
  have D:0<Module.finrank ℝ (SU N):=by rw [dimension (by omega)];exact d_positive H
  letI : Nontrivial (SU N):=Module.nontrivial_of_finrank_pos D
  have D':0<d N:=d_positive H
  have E:((d N-1+2*k:ℕ):ℝ)+1=2*(shape N+k):=by
    unfold shape
    push_cast [Nat.cast_sub (by omega:1≤d N)]
    ring
  have J:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((d N-1+2*k:ℕ):ℝ)) (b:=y)
    (by norm_num) (by linarith [Nat.cast_nonneg (d N-1+2*k) (α:=ℝ)]) Y
  rw [E,show -(2*(shape N+k))/2=-(shape N+k) by ring,
    show 2*(shape N+k)/2=shape N+k by ring] at J
  simp only [Real.rpow_natCast,Real.rpow_two] at J
  unfold raw
  rw [integral_fun_norm_addHaar (volume:Measure (SU N))
    (fun r:ℝ↦r^(2*k)*exp (-y*r^2)),dimension (by omega)]
  change (d N:ℕ)•(volume:Measure (SU N)).real (ball 0 1) • _ = _
  unfold angleFactor
  rw [nsmul_eq_mul,smul_eq_mul]
  simp_rw [smul_eq_mul,←mul_assoc,←pow_add]
  rw [d] at J
  rw [J]
  ring

theorem raw_positive{N:ℕ}(H:1<N)(k:ℕ){y:ℝ}(Y:0<y):0<raw N k y:=by
  rw [actual_radial H k Y]
  have A:=angle_positive H
  have B:=shape_positive H
  exact mul_pos A (mul_pos (mul_pos (rpow_pos_of_pos Y _) (by norm_num)) (Gamma_pos_of_pos (by positivity)))

theorem raw_integrable{N:ℕ}(H:1<N)(k:ℕ){y:ℝ}(Y:0<y):
    Integrable (fun u:SU N↦‖u‖^(2*k)*exp (-y*‖u‖^2)) volume:=
  Integrable.of_integral_ne_zero (raw_positive H k Y).ne'

def rising(a:ℝ)(k:ℕ):ℝ:=∏j∈range k,(a+(j:ℝ))
theorem rising_zero(a:ℝ):rising a 0=1:=by simp [rising]
theorem rising_succ(a:ℝ)(k:ℕ):rising a (k+1)=rising a k*(a+k):=by rw [rising,prod_range_succ];rfl
theorem rising_positive{a:ℝ}(A:0<a)(k:ℕ):0<rising a k:=by
  unfold rising
  exact prod_pos (fun j _↦by positivity)
theorem gamma_ratio{a:ℝ}(A:0<a)(k:ℕ):Gamma (a+k)=Gamma a*rising a k:=by
  induction k with
  | zero=>simp [rising]
  | succ k ih=>
    push_cast
    rw [show a+((k:ℝ)+1)=a+k+1 by ring,Gamma_add_one (by positivity),ih,rising_succ]
    ring

theorem normalized_radial{N:ℕ}(H:1<N)(k:ℕ){y:ℝ}(Y:0<y):
    raw N k y/raw N 0 y=rising (shape N) k/y^k:=by
  rw [actual_radial H k Y,actual_radial H 0 Y]
  simp only [Nat.cast_zero,add_zero]
  rw [show -(shape N+(k:ℝ))= -shape N+(- (k:ℝ)) by ring,rpow_add Y,
    rpow_neg Y.le,rpow_neg Y.le,rpow_natCast,gamma_ratio (shape_positive H)]
  have A:=angle_positive H
  have B:=Gamma_pos_of_pos (shape_positive H)
  have C:=rpow_pos_of_pos Y (shape N)
  field_simp [A.ne',B.ne',C.ne',Y.ne']
  <;>ring
#print axioms actual_radial
#print axioms normalized_radial
end AdS5CFT4.Localization.TTStarRadialMeasure
