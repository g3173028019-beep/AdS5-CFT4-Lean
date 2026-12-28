import AdS5CFT4.Moduli.GlobalBlackNullGeometry
import AdS5CFT4.Protected.D3Hamiltonian
/-! A sphere giant D3 in the actual global
Schwarzschild-AdS5 × S5 product. Keep exterior radial and
AdS azimuthal velocity and the S5 latitude velocity.
The RR S5 orientation and flux are the previously fixed physical
inputs. The external electric C4 component pulls back to zero
for this embedding, whose three spatial tangents are in S5. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalGiant
open Real Matrix Finset
open scoped BigOperators
open GlobalBlackNull
open AdS5CFT4.Protected.D3

def clockA(μ y dy dφ dθ:ℝ):ℝ:=lapse μ y-dy^2/(4*y*lapse μ y)-y*dφ^2-dθ^2
def q(μ y s dy dφ dθ ν:ℝ):ℝ:=clockA μ y dy dφ dθ-(1-s)*ν^2
def liftThermal(y dy dφ dθ ν:ℝ)(x:Four):Tangent:=
  ⟨x 0,dy/(2*sqrt y)*x 0,dθ*x 0,ν*x 0,fun i=>if i=0 then dφ*x 0 else 0,fun i=>x i.succ⟩
def background(μ y s a b:ℝ)(u v:Tangent):ℝ:=
    -(lapse μ y)*u.time*v.time+u.radial*v.radial/lapse μ y+
    y*unit3 a b u.ads v.ads+u.theta*v.theta+(1-s)*u.phi*v.phi+s*unit3 a b u.sphere v.sphere

theorem actual_background{L μ y:ℝ}(Lp:0 < L)(yp:0 < y)(hp:0 < lapse μ y)
    (s a b dt dy dφ dθ ν:ℝ)(S:Three):
    L^2*background μ y s a b
      ⟨dt,dy/(2*sqrt y),dθ,ν,![dφ,0,0],S⟩
      ⟨dt,dy/(2*sqrt y),dθ,ν,![dφ,0,0],S⟩=
      actualProductPair L μ y dt dy dφ 0+L^2*(dθ^2+(1-s)*ν^2+s*unit3 a b S S):=by
  rw [static_pair Lp yp hp]
  have E:unit3 a b ![dφ,0,0] ![dφ,0,0]=dφ^2:=by
    unfold unit3
    change dφ*dφ+(sin a)^2*0*0+(sin a)^2*(sin b)^2*0*0=dφ^2
    ring
  unfold background
  change L^2*(-lapse μ y*dt*dt+(dy/(2*sqrt y))*(dy/(2*sqrt y))/lapse μ y+y*unit3 a b ![dφ,0,0] ![dφ,0,0]+dθ*dθ+(1-s)*ν*ν+s*unit3 a b S S)=_
  rw [E]
  simp only [zero_pow (by decide:2≠0),add_zero]
  field_simp [yp.ne',hp.ne',(sqrt_pos.mpr yp).ne']
  ring_nf
  rw [show (sqrt y)^2=y from sq_sqrt yp.le]
  ring

theorem actual_induced{μ y:ℝ}(yp:0 < y)(hp:0 < lapse μ y)
    (s dy dφ dθ ν a b:ℝ)(x v:Four):
    background μ y s a b (liftThermal y dy dφ dθ ν x) (liftThermal y dy dφ dθ ν v)=
      ∑ i,induced (q μ y s dy dφ dθ ν) s a b i i*x i*v i:=by
  simp [background,liftThermal,unit3,induced,Fin.sum_univ_succ,q,clockA]
  field_simp [yp.ne',hp.ne',(sqrt_pos.mpr yp).ne']
  ring_nf
  rw [show (sqrt y)^2=y from sq_sqrt yp.le]
  ring

def thermalWZ(s y dy dφ dθ ν a b:ℝ):ℝ:=
    s^2*density a b*wedge sphereCoframe (liftThermal y dy dφ dθ ν)
theorem actual_thermalWZ(s y dy dφ dθ ν a b:ℝ):
    thermalWZ s y dy dφ dθ ν a b=density a b*s^2*ν:=by
  have E:Matrix.of (fun i j:Fin 4=>sphereCoframe (liftThermal y dy dφ dθ ν (frameBasis j)) i)=diagonal ![ν,1,1,1]:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [sphereCoframe,liftThermal,frameBasis,diagonal_apply]
  unfold thermalWZ wedge
  rw [E,det_diagonal,Fin.prod_univ_four];simp <;>ring <;>simp

theorem actual_externalWZ_zero(y dy dφ dθ ν:ℝ):wedge adsCoframe (liftThermal y dy dφ dθ ν)=0:=by
  unfold wedge
  apply Matrix.det_eq_zero_of_row_eq_zero 2
  intro j
  simp [adsCoframe,liftThermal,frameBasis]

def lag(μ y s dy dφ dθ ν:ℝ):ℝ:=genericL (volume s) (clockA μ y dy dφ dθ) (1-s) (s^2) 0 ν

theorem actual_lagrangian{μ y s dy dφ dθ ν a b:ℝ}(hs:0 ≤ s)(hq:0 ≤ q μ y s dy dφ dθ ν)(hb:0 ≤ sin b):
    -sqrt (-(induced (q μ y s dy dφ dθ ν) s a b).det)+thermalWZ s y dy dφ dθ ν a b=
      density a b*lag μ y s dy dφ dθ ν:=by
  rw [DBI_density hq hs hb,actual_thermalWZ]
  unfold lag genericL q
  ring

#print axioms actual_background
#print axioms actual_induced
#print axioms actual_lagrangian
#print axioms actual_externalWZ_zero
end AdS5CFT4.Moduli.ThermalGiant
