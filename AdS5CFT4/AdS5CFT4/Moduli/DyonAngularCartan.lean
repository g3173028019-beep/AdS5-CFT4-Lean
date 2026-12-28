import AdS5CFT4.Moduli.DyonAngularVectorIntegral
import AdS5CFT4.Moduli.CoulombStaticRootCharge
/-! Finite Cartan electric/magnetic field angular momentum, in the
original trace normalization. The integer electric charge and
magnetic cocharacter components are an explicit lattice input.
All global-form issues concern which such pairs are admissible. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory Finset
open scoped BigOperators
open AdS5CFT4.Moduli.StaticForce

variable {N:ℕ}
def eCharge (g chi:ℝ)(p m:Fin N→ℤ)(i:Fin N):ℝ:=g*((p i:ℝ)-chi*(m i:ℝ))
def mCharge (g:ℝ)(m:Fin N→ℤ)(i:Fin N):ℝ:=2*π/g*(m i:ℝ)
def DSZ (p1 m1 p2 m2:Fin N→ℤ):ℤ:=∑ i,(p1 i*m2 i-p2 i*m1 i)

theorem charge_pair {g:ℝ}(h:g≠0)(chi:ℝ)(p1 m1 p2 m2:Fin N→ℤ)(i:Fin N):
    (eCharge g chi p1 m1 i*mCharge g m2 i-eCharge g chi p2 m2 i*mCharge g m1 i)/(4*π)=
      ((p1 i*m2 i-p2 i*m1 i:ℤ):ℝ)/2:=by
  unfold eCharge mCharge
  push_cast
  field_simp [h,pi_ne_zero]
  ring

def cartanDensity (g chi:ℝ)(p1 m1 p2 m2:Fin N→ℤ)(d:ℝ)(x:V):V:=
  ∑ i,angularDensity (eCharge g chi p1 m1 i) (eCharge g chi p2 m2 i) (mCharge g m1 i) (mCharge g m2 i) d x

-- Original compact anti-Hermitian Cartan trace, not independent
-- arbitrary normalizations of the two color-field systems.
def colorContraction(g:ℝ)(u v:Fin N→ℝ):ℝ:=
  -((Matrix.trace (compactDiag g u*compactDiag g v)).re)/g^2

theorem actual_color_contraction {g:ℝ}(gp:0<g)(u v:Fin N→ℝ):
    colorContraction g u v=∑ i,u i*v i:=by
  unfold colorContraction
  rw [cartan_trace]
  simp only [Complex.ofReal_re]
  unfold StaticForce.dot
  field_simp [gp.ne']

def originalPoynting (g:ℝ)(E B:Fin N→V):V:=
  WithLp.toLp 2 ![
    colorContraction g (fun i=>E i 1) (fun i=>B i 2)-colorContraction g (fun i=>E i 2) (fun i=>B i 1),
    colorContraction g (fun i=>E i 2) (fun i=>B i 0)-colorContraction g (fun i=>E i 0) (fun i=>B i 2),
    colorContraction g (fun i=>E i 0) (fun i=>B i 1)-colorContraction g (fun i=>E i 1) (fun i=>B i 0)]

theorem original_poynting_sum {g:ℝ}(gp:0<g)(E B:Fin N→V):
    originalPoynting g E B=∑ i,cross3 (E i) (B i):=by
  ext j
  fin_cases j <;> simp [originalPoynting,actual_color_contraction gp,cross3,WithLp.ofLp_sum,Finset.sum_apply,sum_sub_distrib]

theorem cross_sum (x:V)(u:Fin N→V):
    cross3 x (∑ i,u i)=∑ i,cross3 x (u i):=by
  ext j
  fin_cases j <;> simp [cross3,WithLp.ofLp_sum,Finset.sum_apply,mul_sum,sum_sub_distrib]

theorem original_cartan_density {g:ℝ}(gp:0<g)(chi:ℝ)(p1 m1 p2 m2:Fin N→ℤ)(d:ℝ)(x:V):
    cross3 x (originalPoynting g
      (fun i=>electric (eCharge g chi p1 m1 i) (eCharge g chi p2 m2 i) d x)
      (fun i=>magnetic (mCharge g m1 i) (mCharge g m2 i) d x))=
        cartanDensity g chi p1 m1 p2 m2 d x:=by
  rw [original_poynting_sum gp,cross_sum]
  rfl

theorem actual_cartan_L1 (g chi:ℝ)(p1 m1 p2 m2:Fin N→ℤ){d:ℝ}(dp:0<d):
    Integrable (cartanDensity g chi p1 m1 p2 m2 d):=by
  unfold cartanDensity
  exact integrable_finsetSum _ (fun i _=>actual_angular_L1 _ _ _ _ dp)

theorem actual_cartan_angular_momentum {g:ℝ}(gp:0<g)(chi:ℝ)(p1 m1 p2 m2:Fin N→ℤ){d:ℝ}(dp:0<d):
    (∫x:V,cartanDensity g chi p1 m1 p2 m2 d x)=axis ((DSZ p1 m1 p2 m2:ℝ)/2):=by
  unfold cartanDensity
  rw [integral_finsetSum _ (fun i _=>actual_angular_L1 _ _ _ _ dp)]
  simp_rw [actual_measured_angular_momentum _ _ _ _ dp,charge_pair gp.ne']
  ext j
  fin_cases j <;> simp [axis,DSZ,WithLp.ofLp_sum,Finset.sum_apply]
  rw [←sum_sub_distrib,←sum_div]

#print axioms original_cartan_density
#print axioms actual_cartan_L1
#print axioms actual_cartan_angular_momentum
end AdS5CFT4.Moduli.DyonAngular
