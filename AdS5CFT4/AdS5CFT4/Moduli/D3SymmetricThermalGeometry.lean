import AdS5CFT4.Moduli.D3PolyakovAction
import AdS5CFT4.Localization.D3Slicing
/-! Selected finite-temperature symmetric Wilson source: D3
wrapped on the genuine boundary spatial S² with arbitrary radial
shape r(z) in the planar black AdS5 throat. In dimensionless
coordinates z_h=1 and with overall L² suppressed, the true
five-metric is pulled back to (t,z,θ,φ). Its electric Born-Infeld
block and actual RR four-form primitive determine the flat
fixed-charge Routhian. The Euclidean electric continuation and
standard D3 RR orientation remain explicitly chosen inputs. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3SymmetricThermal
open Real Matrix Set
open scoped BigOperators

def f(z:ℝ):ℝ:=Localization.ThermalString.black z
abbrev V5:=Fin 5→ℝ
abbrev V4:=Fin 4→ℝ

def bulkGram(z r θ:ℝ)(u v:V5):ℝ:=
    (-f z*u 0*v 0+u 1*v 1+r^2*u 2*v 2+r^2*(sin θ)^2*u 3*v 3+u 4*v 4/f z)/z^2

def tangents(w:ℝ):Fin 4→V5:=![
  ![1,0,0,0,0], ![0,w,0,0,1], ![0,0,1,0,0], ![0,0,0,1,0]]

def induced(z r θ w:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
    fun i j=>bulkGram z r θ (tangents w i) (tangents w j)

def electric(E:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
    !![0,E,0,0;-E,0,0,0;0,0,0,0;0,0,0,0]

def dbiMatrix(z r θ w E:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=induced z r θ w+electric E

theorem actual_induced_gram(z r θ w:ℝ):
    induced z r θ w=diagonal ![-f z/z^2,(w^2+(f z)⁻¹)/z^2,r^2/z^2,r^2*(sin θ)^2/z^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [induced,bulkGram,tangents,Matrix.diagonal_apply] <;>ring

theorem f_pos{z:ℝ}(hz:z∈Ioo (0:ℝ) 1):0<f z:=by
  unfold f Localization.ThermalString.black
  exact sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by norm_num))

def area2(z w:ℝ):ℝ:=sqrt (1+f z*w^2)/z^2
def areaSphere(z r:ℝ):ℝ:=r^2/z^2
def rr(z:ℝ):ℝ:=1/z^4-1
def wz(z r w:ℝ):ℝ:=rr z*r^2*w

theorem rr_derivative{z:ℝ}(hz:z≠0):
    HasDerivAt rr (-4/z^5) z:=by
  have H:=(hasDerivAt_const z (1:ℝ)).div ((hasDerivAt_id' z).pow 4) (pow_ne_zero _ hz)
  unfold rr
  apply (H.sub_const 1).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem rr_horizon_zero:rr 1=0:=by norm_num [rr]

/-- The horizon-regular potential vanishes quadratically in the
actual smooth cigar radius, so its apparent time-angle factor
has a regular Cartesian pullback. -/
theorem actual_rr_tip{L H:ℝ}(Lp:0<L)(Hp:0<H)(ρ:ℝ):
    rr (H/Polyakov.radius L H (ρ^2))=
      ρ^2*(4/L^2+6*ρ^2/L^4+4*ρ^4/L^6+ρ^6/L^8):=by
  unfold rr Polyakov.radius Polyakov.c
  have r:0<H+H/L^2*ρ^2:=by positivity
  field_simp [Lp.ne',Hp.ne',r.ne']
  ring

theorem actual_DBI_determinant{z:ℝ}(hz:z∈Ioo (0:ℝ) 1)(r θ w E:ℝ):
    -(dbiMatrix z r θ w E).det=
      (area2 z w^2-E^2)*(areaSphere z r)^2*(sin θ)^2:=by
  have F:0<f z:=f_pos hz
  rw [dbiMatrix,actual_induced_gram]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [electric,Matrix.det_fin_three,Matrix.submatrix,Matrix.diagonal_apply,Fin.succAbove,Fin.succ]
  unfold area2 areaSphere
  rw [div_pow,sq_sqrt (by positivity :0≤1+f z*w^2)]
  field_simp [hz.1.ne',F.ne']
  ring

theorem actual_DBI_density{z r θ w e:ℝ}(hz:z∈Ioo (0:ℝ) 1)(hr:0<r)
    (he:e∈Icc (-1:ℝ) 1)(ht:0≤sin θ):
    sqrt (-(dbiMatrix z r θ w (area2 z w*e)).det)=
      area2 z w*areaSphere z r*sin θ*sqrt (1-e^2):=by
  have F:=f_pos hz
  have V:0<area2 z w:=by
    unfold area2
    exact div_pos (sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg F.le (sq_nonneg w)))) (sq_pos_of_pos hz.1)
  have S:0<areaSphere z r:=div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hz.1)
  have E:0≤1-e^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (show 0≤1+e by linarith [he.1])]
  rw [actual_DBI_determinant hz]
  have H:(area2 z w^2-(area2 z w*e)^2)*(areaSphere z r)^2*sin θ^2=
      (area2 z w)^2*(areaSphere z r)^2*(sin θ)^2*(1-e^2):=by ring
  rw [H,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity),
    sqrt_sq V.le,sqrt_sq S.le,sqrt_sq ht]

/-- The physical RR WZ and F1 displacement are normalized by
T3 L⁴ times the actual S² sphere area. q=κ, not an imposed
unrelated local parameter. -/
theorem actual_charge_normalization {L gs α rr0:ℝ}(Lp:0<L)(gp:0<gs)(ap:0<α)(rp:0<rr0)
    (N k:ℕ)(Np:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) rr0=(2*Real.pi)^4*α^2*N)(κ:ℝ):
    Localization.WilsonD3.scale L gs α*(2*Real.pi*α/L^2)*κ=k ↔
      κ=(k:ℝ)*L^2/(4*(N:ℝ)*α):=by
  rw [Localization.WilsonD3.calibrated_scale gp ap rp N flux]
  have NN:(N:ℝ)≠0:=by exact_mod_cast Np.ne'
  constructor <;>intro h
  · apply (eq_div_iff (by positivity)).mpr
    field_simp [Lp.ne',NN,ap.ne',Real.pi_ne_zero] at h
    linear_combination h
  · rw [h]
    field_simp [Lp.ne',NN,ap.ne',Real.pi_ne_zero]
    ring

#print axioms actual_induced_gram
#print axioms rr_derivative
#print axioms actual_rr_tip
#print axioms actual_DBI_density
#print axioms actual_charge_normalization
end AdS5CFT4.Moduli.D3SymmetricThermal
