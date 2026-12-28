import AdS5CFT4.Moduli.D3KKShockHarmonic
/-! Actual Cartesian radial differentiation of the independently
normalized three-dimensional Green kernel. No flat-space
Hessian trace is assigned by definition. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Real Filter Set
open AdS5CFT4.Gauge.IIBLinear (shift shift0)
open AdS5CFT4.Gauge.Chaos (yukawa y_jet yD yDD screened_eq)
open scoped Topology BigOperators
set_option maxHeartbeats 600000

def normSq(x:Ext):ℝ:=∑i,(x i)^2
def radius(x:Ext):ℝ:=sqrt (normSq x)
def radial(f:ℝ→ℝ)(x:Ext):ℝ:=f (radius x)

theorem radius_sq(x:Ext):(radius x)^2=normSq x:=by
  unfold radius
  exact sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg (x i))

theorem normSq_axis(x:Ext)(i:Fin 3)(t:ℝ):normSq (shift x i t)=normSq x+2*x i*t+t^2:=by
  unfold normSq
  have E (j:Fin 3):(shift x i t j)^2=(x j)^2+(if j=i then 2*x i*t+t^2 else 0):=by
    by_cases h:j=i
    · subst j; simp [shift]; ring
    · simp [shift,h]
  simp_rw [E,Finset.sum_add_distrib]
  simp
  ring

theorem radius_deriv(x:Ext)(i:Fin 3)(hp:0<radius x):
    HasDerivAt (fun t=>radius (shift x i t)) (x i/radius x) 0:=by
  have H:(fun t:ℝ=>radius (shift x i t))=fun t:ℝ=>sqrt (normSq x+2*x i*t+t^2):=by
    funext t; rw [radius,normSq_axis]
  rw [H]
  have D:HasDerivAt (fun t:ℝ=>normSq x+2*x i*t+t^2) (2*x i) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*x i)).const_add (normSq x)).fun_add ((hasDerivAt_id' (0:ℝ)).pow 2)
  have P:0<normSq x:=by rw [←radius_sq];positivity
  apply (D.sqrt (by simp [P.ne'])).congr_deriv
  simp [radius]
  ring

theorem radial_part(f d:ℝ→ℝ)(x:Ext)(i:Fin 3)(hp:0<radius x)
    (F:HasDerivAt f (d (radius x)) (radius x)):
    part (radial f) x i=d (radius x)*x i/radius x:=by
  have D:=radius_deriv x i hp
  have F':HasDerivAt f (d (radius x)) (radius (shift x i 0)):=by simpa only [shift0]
  have J:HasDerivAt (fun t=>f (radius (shift x i t))) (d (radius x)*(x i/radius x)) 0:=F'.comp 0 D
  change deriv (fun t=>f (radius (shift x i t))) 0=_
  rw [J.deriv]
  ring

theorem radial_diag(f d e:ℝ→ℝ)(x:Ext)(i:Fin 3)(hp:0<radius x)
    (F:∀r>0,HasDerivAt f (d r) r)(D:∀r>0,HasDerivAt d (e r) r):
    hess (radial f) x i i=e (radius x)*(x i)^2/(radius x)^2+
       d (radius x)*(1/radius x-(x i)^2/(radius x)^3):=by
  have R:=radius_deriv x i hp
  have hp0:0<radius (shift x i 0):=by simpa only [shift0]
  have N:∀ᶠ t in 𝓝 (0:ℝ),0<radius (shift x i t):=continuousAt_const.eventually_lt R.continuousAt hp0
  have eq:(fun t=>part (radial f) (shift x i t) i)=ᶠ[𝓝 0]
    (fun t=>d (radius (shift x i t))*(x i+t)/radius (shift x i t)):=by
    filter_upwards [N] with t ht
    rw [radial_part f d _ _ ht (F _ ht)]
    simp [shift]
  unfold hess
  rw [eq.deriv_eq]
  have J:HasDerivAt (fun t=>d (radius (shift x i t))) (e (radius x)*(x i/radius x)) 0:=by
    have F':HasDerivAt d (e (radius x)) (radius (shift x i 0)):=by simpa only [shift0] using D _ hp
    exact F'.comp 0 R
  have Q:= (J.fun_mul ((hasDerivAt_id' (0:ℝ)).const_add (x i))).fun_div R hp0.ne'
  rw [Q.deriv,shift0]
  simp
  field_simp [hp.ne']
  ring

theorem radial_lap(f d e:ℝ→ℝ)(x:Ext)(hp:0<radius x)
    (F:∀r>0,HasDerivAt f (d r) r)(D:∀r>0,HasDerivAt d (e r) r):
    lap (radial f) x=e (radius x)+2/radius x*d (radius x):=by
  unfold lap
  simp_rw [radial_diag f d e x _ hp F D,
    show ∀a:ℝ,e (radius x)*a^2/(radius x)^2+d (radius x)*(1/radius x-a^2/(radius x)^3)
       =(e (radius x)/(radius x)^2-d (radius x)/(radius x)^3)*a^2+d (radius x)/radius x by intro a; ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  change (e (radius x)/(radius x)^2-d (radius x)/(radius x)^3)*normSq x+_ = _
  rw [←radius_sq]
  norm_num [Finset.sum_const]
  field_simp [hp.ne']
  <;> ring

theorem yukawa_cartesian(m:ℝ)(x:Ext)(hp:0<radius x):
    lap (radial (yukawa m)) x=m^2*radial (yukawa m) x:=by
  rw [radial_lap _ (yD m) (yDD m) x hp (fun r hr=>(y_jet m hr).1)
    (fun r hr=>(y_jet m hr).2)]
  unfold radial
  linarith [screened_eq m hp]

#print axioms radius_deriv
#print axioms radial_diag
#print axioms radial_lap
#print axioms yukawa_cartesian
end AdS5CFT4.Moduli.KKShock
