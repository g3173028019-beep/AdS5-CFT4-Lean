import AdS5CFT4.SUSY.HooftLineDisplacementImproveFlux
import AdS5CFT4.SUSY.HooftLineDisplacementSphereLinear
/-! Original full linearized improved stress flux in the
selected affine regular Cartan jet near the magnetic pole.
The 1/6 scalar improvement cancels only after the actual
sphere integral. Constant orientation sign is outward flux;
the squared displacement is orientation independent.
Regular higher transverse jets and time derivatives are
subleading as r→0; a selected time-jet bound is below. -/
noncomputable section
open BigOperators Real Filter
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
def physicalLocalFlux(b A r g:ℝ)(U V:Fin 3→ℝ)(u φ:ℝ)(i:Fin 3):ℝ:=
 (2/g^2)*r^2*((∑j:Fin 3,n u φ j*magFirst (poleB b r (n u φ)) U i j)+
 (∑j:Fin 3,n u φ j*scalarFirst (poleS b r (n u φ)) V i j))+
 improveNormal b A r (n u φ) V i/(3*g^2)
def fullForce(b A r g:ℝ)(U V:Fin 3→ℝ)(i:Fin 3):ℝ:=
 sphereIntegral (fun u φ=>physicalLocalFlux b A r g U V u φ i)
theorem actual_full_force(b A r g:ℝ)(hr:0<r)(hg:g≠0)(U V:Fin 3→ℝ)(i:Fin 3):
 fullForce b A r g U V i= -4*π*b/g^2*(U i+V i):=by
 let c:= -b/g^2*(U i+V i)+b*V i/(3*g^2)
 let a:Fin 3→ℝ:=fun j=>if j=i then -2*b*A/(3*g^2*r) else 0
 let B:Fin 3→Fin 3→ℝ:=fun j k=>if j=i then -b/g^2*V k else 0
 have E:∀u:ℝ,0<u→u<1→∀φ,physicalLocalFlux b A r g U V u φ i=spherePoly c a B u φ:=by
  intro u h k φ
  have N:=radius_dot h k φ
  rw [physicalLocalFlux,actual_minimal_flux b r g hr.ne' _ _ _ N,actual_improve_normal b A r hr _ _ N]
  unfold spherePoly c a B dot3
  fin_cases i <;>simp [Fin.sum_univ_three] <;>field_simp [hg,hr.ne'] <;>ring
 have H:fullForce b A r g U V i=sphereIntegral (spherePoly c a B):=by
  unfold fullForce sphereIntegral
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  apply intervalIntegral.integral_congr
  intro φ _
  change 2*physicalLocalFlux b A r g U V u φ i=2*spherePoly c a B u φ
  rw [E u hu.1 hu.2 φ]
 rw [H,actual_sphere_poly]
 unfold c B
 fin_cases i <;>simp [Fin.sum_univ_three] <;>field_simp [hg] <;>ring
-- Under a fixed finite smooth time jet, the actual cross-term
-- time-Laplacian contribution times r² is of this form.
def timeJetFlux(b A:ℝ)(S N:Fin 3→ℝ)(i:Fin 3)(r:ℝ):ℝ:=
 b*(r*A+r^2*dot3 N S)*N i
theorem actual_time_decay(b A:ℝ)(S N:Fin 3→ℝ)(i:Fin 3):
 Tendsto (timeJetFlux b A S N i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
 have C:Continuous (timeJetFlux b A S N i):=by unfold timeJetFlux;fun_prop
 have H:=C.continuousAt (x:=0)
 have T:Tendsto (timeJetFlux b A S N i) (𝓝 (0:ℝ)) (𝓝 0):=by
  have E:timeJetFlux b A S N i 0=0:=by simp [timeJetFlux]
  have J:Tendsto (timeJetFlux b A S N i) (𝓝 (0:ℝ)) (𝓝 (timeJetFlux b A S N i 0)):=H
  rw [E] at J
  exact J
 exact T.mono_left nhdsWithin_le_nhds
#print axioms actual_full_force
#print axioms actual_time_decay
end AdS5CFT4.SUSY.HooftLine
