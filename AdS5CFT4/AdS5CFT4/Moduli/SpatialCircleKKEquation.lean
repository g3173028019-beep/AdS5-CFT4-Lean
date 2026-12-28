import AdS5CFT4.Moduli.SpatialCircleKKGeometry
/-! True actual Lorentzian scalar field on the compact-coordinate
soliton. All original coordinate derivative and flux components
are retained; the circle term is fixed by the genuine compact
metric and is not appended as a conjectural KK mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.KK
open Real Matrix Filter Set Finset
open scoped Matrix Topology
open AdS5CFT4.Gauge.AxionScreen (p w domain)
abbrev Point:=Fin 5→ℝ

def chart(L H:ℝ)(x:Point)(i:Fin 5):ℝ:=if i=4 then H/x 4 else L^2/H*x i
theorem chart_jet {L H:ℝ}(x:Point)(up:0<x 4)(i j:Fin 5):
    HasDerivAt (fun s:ℝ=>chart L H (Function.update x i s) j)
      (chartJac L H (x 4) j i) (x i):=by
  by_cases h:i=j
  · subst j
    by_cases k:i=4
    · subst i
      simpa [chart,chartJac,Matrix.diagonal_apply_eq,Function.update_self,neg_div,div_eq_mul_inv] using
        (((hasDerivAt_id' (x 4)).inv up.ne').const_mul H)
    · have E:chartJac L H (x 4) i i=L^2/H:=by
        fin_cases i <;>simp_all [chartJac,Fin.ext_iff]
      rw [E]
      simpa [chart,Function.update_self,k] using ((hasDerivAt_id (x i)).const_mul (L^2/H))
  · have E:(fun s:ℝ=>chart L H (Function.update x i s) j)=fun _=>chart L H x j:=by
      funext s
      unfold chart
      by_cases k:j=4
      · subst j;simp [Function.update_of_ne (Ne.symm h)]
      · simp [k,Function.update_of_ne (Ne.symm h)]
    rw [E,chartJac,Matrix.diagonal_apply_ne _ (Ne.symm h)]
    exact hasDerivAt_const _ _

def field(μ k:ℝ)(φ:ℝ→ℝ)(x:Point):ℝ:=φ (x 4)*cos (μ*x 0)*cos (k*x 3)
def gradient(μ k:ℝ)(φ d:ℝ→ℝ)(x:Point)(i:Fin 5):ℝ:=
  ![-μ*φ (x 4)*sin (μ*x 0)*cos (k*x 3),0,0,
    -k*φ (x 4)*cos (μ*x 0)*sin (k*x 3),d (x 4)*cos (μ*x 0)*cos (k*x 3)] i

theorem actual_field_gradient(μ k:ℝ)(φ d:ℝ→ℝ)(x:Point)
    (jet:HasDerivAt φ (d (x 4)) (x 4))(i:Fin 5):
    HasDerivAt (fun t:ℝ=>field μ k φ (Function.update x i t)) (gradient μ k φ d x i) (x i):=by
  have T:HasDerivAt (fun t:ℝ=>field μ k φ (Function.update x (0:Fin 5) t)) (gradient μ k φ d x 0) (x 0):=by
    have J:=((((hasDerivAt_id (x 0)).const_mul μ).cos).const_mul (φ (x 4))).mul_const (cos (k*x 3))
    convert J using 1 <;>simp [field,gradient,id_eq,Function.update_apply,Fin.ext_iff] <;>ring <;>simp
  have E₁:(fun t:ℝ=>field μ k φ (Function.update x (1:Fin 5) t))=fun _=>field μ k φ x:=by
    funext t;simp [field,Function.update_apply,Fin.ext_iff]
  have E₂:(fun t:ℝ=>field μ k φ (Function.update x (2:Fin 5) t))=fun _=>field μ k φ x:=by
    funext t;simp [field,Function.update_apply,Fin.ext_iff]
  have J₁:HasDerivAt (fun t:ℝ=>field μ k φ (Function.update x (1:Fin 5) t)) (gradient μ k φ d x 1) (x 1):=by
    rw [E₁];simpa [gradient] using hasDerivAt_const (x 1) (field μ k φ x)
  have J₂:HasDerivAt (fun t:ℝ=>field μ k φ (Function.update x (2:Fin 5) t)) (gradient μ k φ d x 2) (x 2):=by
    rw [E₂];simpa [gradient] using hasDerivAt_const (x 2) (field μ k φ x)
  have C:HasDerivAt (fun t:ℝ=>field μ k φ (Function.update x (3:Fin 5) t)) (gradient μ k φ d x 3) (x 3):=by
    have J:=(((hasDerivAt_id (x 3)).const_mul k).cos).const_mul (φ (x 4)*cos (μ*x 0))
    convert J using 1 <;>simp [field,gradient,id_eq,Function.update_apply,Fin.ext_iff] <;>ring <;>simp
  have R:HasDerivAt (fun t:ℝ=>field μ k φ (Function.update x (4:Fin 5) t)) (gradient μ k φ d x 4) (x 4):=by
    have J:=(jet.mul_const (cos (μ*x 0))).mul_const (cos (k*x 3))
    convert J using 1 <;>simp [field,gradient,id_eq,Function.update_apply,Fin.ext_iff]
  fin_cases i
  · exact T
  · exact J₁
  · exact J₂
  · exact C
  · exact R

def scalarFlux(L μ k:ℝ)(φ d:ℝ→ℝ)(x:Point)(i:Fin 5):ℝ:=
  ∑j:Fin 5,volumeDensity L (x 4)*(inverseMetric L (x 4)) i j*gradient μ k φ d x j
theorem scalarFlux_diagonal(L μ k:ℝ)(φ d:ℝ→ℝ)(x:Point)(i:Fin 5):
    scalarFlux L μ k φ d x i=densInv L (x 4) i*gradient μ k φ d x i:=by
  unfold scalarFlux densInv inverseMetric
  simp [Matrix.diagonal_apply,mul_ite,ite_mul]

def divergence(L μ k:ℝ)(φ d:ℝ→ℝ)(x:Point):ℝ:=
  ∑i:Fin 5,deriv (fun t:ℝ=>scalarFlux L μ k φ d (Function.update x i t) i) (x i)

theorem actual_divergence {L:ℝ}(lp:0<L)(μ k:ℝ)(φ d:ℝ→ℝ)(x:Point)(hu:x 4∈domain)
    {pd:ℝ}(jet:HasDerivAt (fun u=>p u*d u) pd (x 4)):
    divergence L μ k φ d x=
      L^3*(pd+(μ^2*w (x 4)-k^2*w (x 4)/f (x 4))*φ (x 4))*cos (μ*x 0)*cos (k*x 3):=by
  have T (t:ℝ) :scalarFlux L μ k φ d (Function.update x 0 t) 0=
      (L^3*w (x 4)*μ*φ (x 4)*cos (k*x 3))*sin (μ*t):=by
    rw [scalarFlux_diagonal]
    rw [show (Function.update x 0 t) 4=x 4 by simp [Function.update_apply,Fin.ext_iff],time_weight lp hu]
    simp [gradient,Function.update_apply,Fin.ext_iff] <;>ring <;>simp
  have circ (t:ℝ) :scalarFlux L μ k φ d (Function.update x 3 t) 3=
      (-L^3*w (x 4)/f (x 4)*k*φ (x 4)*cos (μ*x 0))*sin (k*t):=by
    rw [scalarFlux_diagonal]
    rw [show (Function.update x 3 t) 4=x 4 by simp [Function.update_apply,Fin.ext_iff],circle_weight lp hu]
    simp [gradient,Function.update_apply,Fin.ext_iff] <;>ring <;>simp
  have Z₁ (t:ℝ) :scalarFlux L μ k φ d (Function.update x 1 t) 1=0:=by
    rw [scalarFlux_diagonal];simp [gradient]
  have Z₂ (t:ℝ) :scalarFlux L μ k φ d (Function.update x 2 t) 2=0:=by
    rw [scalarFlux_diagonal];simp [gradient]
  have R:(fun t:ℝ=>scalarFlux L μ k φ d (Function.update x 4 t) 4)=ᶠ[𝓝 (x 4)]
      (fun t=>L^3*cos (μ*x 0)*cos (k*x 3)*(p t*d t)):=by
    filter_upwards [(isOpen_Ioo.mem_nhds hu)] with t ht
    rw [scalarFlux_diagonal,Function.update_self,radial_weight lp ht]
    simp [gradient,Function.update_apply,Fin.ext_iff] <;>ring <;>simp
  unfold divergence
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  -- Evaluate each coordinate derivative with the actual flux identity.
  change deriv (fun t:ℝ=>scalarFlux L μ k φ d (Function.update x 0 t) 0) (x 0)+
    (deriv (fun t:ℝ=>scalarFlux L μ k φ d (Function.update x 1 t) 1) (x 1)+
    (deriv (fun t:ℝ=>scalarFlux L μ k φ d (Function.update x 2 t) 2) (x 2)+
    (deriv (fun t:ℝ=>scalarFlux L μ k φ d (Function.update x 3 t) 3) (x 3)+
    deriv (fun t:ℝ=>scalarFlux L μ k φ d (Function.update x 4 t) 4) (x 4))))=_
  rw [funext T,funext circ,funext Z₁,funext Z₂,R.deriv_eq]
  have JT:=((((hasDerivAt_id (x 0)).const_mul μ).sin).const_mul
    (L^3*w (x 4)*μ*φ (x 4)*cos (k*x 3))).deriv
  have JC:=((((hasDerivAt_id (x 3)).const_mul k).sin).const_mul
    (-L^3*w (x 4)/f (x 4)*k*φ (x 4)*cos (μ*x 0))).deriv
  simp only [id_eq,mul_one] at JT JC
  rw [JT,JC,(jet.const_mul _).deriv]
  simp
  ring

#print axioms chart_jet
#print axioms actual_field_gradient
#print axioms actual_divergence
end AdS5CFT4.Moduli.SpatialCircle.KK
