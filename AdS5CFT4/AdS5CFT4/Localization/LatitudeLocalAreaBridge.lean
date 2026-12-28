import AdS5CFT4.Localization.LatitudeLocalCutoff
import AdS5CFT4.Localization.SphereWilsonPeriod
/-! # Independence check of the actual polar string coefficient and cap areas
The true cutoff F1 limit has a signed polar separation factor.
Rewrite it in terms of the complementary cap fractions without
putting in the expected result. This is exactly the prefactor
of the independent normalized matrix-model formula (Giombi–Pestun
Eq.4.24); the Bessel ratio is handled separately. Unit radius,
stable northern latitude, both polar insertions.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeLocalAreaBridge
open LatitudeLocalCutoff SphereWilsonPeriod

def near(h e:ℝ):ℝ:=(1-e*h)/2
def opposite(h e:ℝ):ℝ:=(1+e*h)/2
theorem signed_abs {e:ℝ}(E:e^2=1):|e|=1:=by
  apply (sq_eq_sq₀ (abs_nonneg e) (by norm_num)).mp
  rw [sq_abs,E]
  norm_num
theorem positive_fractions {h e:ℝ}(H:h∈Ioo (0:ℝ) 1)(E:e^2=1):
    0<near h e ∧0<opposite h e:=by
  have A:|e*h|<1:=by rw [abs_mul,signed_abs E,one_mul,abs_of_pos H.1]; exact H.2
  rw [abs_lt] at A
  unfold near opposite
  constructor <;>linarith

theorem product_fraction {c h e:ℝ}(R:c^2+h^2=1)(E:e^2=1):
    near h e*opposite h e=c^2/4:=by
  unfold near opposite
  linear_combination -(h^2/4)*E-(1/4:ℝ)*R

theorem fraction_root {c h e:ℝ}(C:0<c)(H:h∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1):
    sqrt (near h e*opposite h e)=c/2:=by
  rw [product_fraction R E,show c^2/4=(c/2)^2 by ring,sqrt_sq (by positivity)]
theorem ratio_root {c h e:ℝ}(C:0<c)(H:h∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1):
    sqrt (opposite h e/near h e)=c/(1-e*h):=by
  have P:=positive_fractions H E
  have D:0<1-e*h:=by have :=P.1;unfold near at this;linarith
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (div_nonneg P.2.le P.1.le)]
  unfold near opposite
  field_simp [D.ne']
  linear_combination -h^2*E-R

def areaWeight(h e:ℝ)(J N:ℕ):ℝ:=
  sqrt J/(N:ℝ)/(sqrt 2)^J*e^J*sqrt (near h e*opposite h e)*(sqrt (opposite h e/near h e))^J

theorem coefficient_eq {c h e:ℝ}(C:0<c)(H:h∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1)(J N:ℕ):
    c*sqrt J/(2*N)*(sqrt 2)^J*(e*c/(2*(1-e*h)))^J=areaWeight h e J N:=by
  have D:0<1-e*h:=by have :=(positive_fractions H E).1;unfold near at this;linarith
  have X:0<sqrt 2:=sqrt_pos.2 (by norm_num)
  have Q:sqrt 2*(e*c/(2*(1-e*h)))=e*sqrt (opposite h e/near h e)/sqrt 2:=by
    rw [ratio_root C H R E]
    field_simp [D.ne',X.ne']
    rw [sq_sqrt (by norm_num : 0≤(2:ℝ))]
    ring
  calc
    _=c*sqrt J/(2*N)*(sqrt 2*(e*c/(2*(1-e*h))))^J:=by rw [mul_pow];ring
    _=_:=by
      rw [Q,div_pow,mul_pow]
      unfold areaWeight
      rw [fraction_root C H R E]
      ring

theorem actual_area_limit {c h e:ℝ}(C:c∈Ioo (0:ℝ) 1)(H:h∈Ioo (0:ℝ) 1)(R:c^2+h^2=1)(E:e^2=1)
    {J N:ℕ}(J0:2≤J)(N0:0<N):
    Tendsto (bulkNormalized c h e J N) (𝓝[>] (0:ℝ)) (𝓝 (areaWeight h e J N)):=by
  have D:0<1-e*h:=by have :=(positive_fractions H E).1;unfold near at this;linarith
  rw [←coefficient_eq C.1 H R E]
  exact polar_bulk C R E D.ne' J0 N0

theorem north_area(a:ℝ):near (cos a) 1=north a/(4*π) ∧opposite (cos a) 1=south a/(4*π):=by
  unfold near opposite north south
  constructor <;>field_simp [pi_ne_zero] <;>ring

theorem south_area(a:ℝ):near (cos a) (-1)=south a/(4*π) ∧opposite (cos a) (-1)=north a/(4*π):=by
  unfold near opposite north south
  constructor <;>field_simp [pi_ne_zero] <;>ring

#print axioms ratio_root
#print axioms actual_area_limit
end AdS5CFT4.Localization.LatitudeLocalAreaBridge
