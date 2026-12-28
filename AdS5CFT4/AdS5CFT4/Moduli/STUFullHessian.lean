import AdS5CFT4.Moduli.STUPaperStability
/-! Exact full four-parameter second variation of the STU energy.
Let x_i=j_i/s. Every tangent vector is parametrized uniquely by
δs=sα and δj_i=s[α x_i+(1+x_i²)y_i]. The energy Hessian normalized
by its positive energy is an actual square plus the symmetric
three-charge Schur-complement quadratic form. No determinant-only
shortcut is taken. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology
def drift (α:ℝ)(x y:Charge):Charge:=fun i=>α*x i+(1+x i^2)*y i
def sf (α t:ℝ):ℝ:=1+t*α
def cf (x b t:ℝ):ℝ:=x+t*b
def nG (α x b t:ℝ):ℝ:=sf α t^2+cf x b t^2
def Gd (α x b t:ℝ):ℝ:=2*sf α t*α+2*cf x b t*b
def logGd(α x b t:ℝ):ℝ:=Gd α x b t/nG α x b t
def logGdd(α x b t:ℝ):ℝ:=2*(α^2+b^2)/nG α x b t-(Gd α x b t)^2/(nG α x b t)^2
def logState(s α:ℝ)(x b:Charge)(t:ℝ):ℝ:=
  (4*log s+log (nG α (x 0) (b 0) t)+log (nG α (x 1) (b 1) t)+log (nG α (x 2) (b 2) t)-2*log (sf α t))/3
def stateN(s α:ℝ)(x b:Charge)(t:ℝ):ℝ:=exp (logState s α x b t)
def stateD(α:ℝ)(x b:Charge)(t:ℝ):ℝ:=
  (logGd α (x 0) (b 0) t+logGd α (x 1) (b 1) t+logGd α (x 2) (b 2) t-2*α/sf α t)/3
def stateDD(α:ℝ)(x b:Charge)(t:ℝ):ℝ:=
  (logGdd α (x 0) (b 0) t+logGdd α (x 1) (b 1) t+logGdd α (x 2) (b 2) t+2*α^2/sf α t^2)/3
theorem nG_pos {α t:ℝ}(p:0<sf α t)(x b:ℝ):0<nG α x b t:=by
  unfold nG
  positivity
theorem sf_jet(α t:ℝ):HasDerivAt (sf α) α t:=by
  apply (((hasDerivAt_id t).mul_const α).const_add 1).congr_deriv;simp
theorem cf_jet(x b t:ℝ):HasDerivAt (cf x b) b t:=by
  apply (((hasDerivAt_id t).mul_const b).const_add x).congr_deriv;simp
theorem nG_jet(α x b t:ℝ):HasDerivAt (nG α x b) (Gd α x b t) t:=by
  exact (((sf_jet α t).pow 2).add ((cf_jet x b t).pow 2)).congr_deriv (by unfold Gd;ring)
theorem Gd_jet(α x b t:ℝ):HasDerivAt (Gd α x b) (2*(α^2+b^2)) t:=by
  apply ((((sf_jet α t).const_mul 2).mul_const α).add (((cf_jet x b t).const_mul 2).mul_const b)).congr_deriv
  ring
theorem logG_jet {α t:ℝ}(p:0<sf α t)(x b:ℝ):
    HasDerivAt (fun t=>log (nG α x b t)) (logGd α x b t) t:=(nG_jet α x b t).log (nG_pos p x b).ne'
theorem logGd_jet {α t:ℝ}(p:0<sf α t)(x b:ℝ):
    HasDerivAt (logGd α x b) (logGdd α x b t) t:=by
  apply ((Gd_jet α x b t).div (nG_jet α x b t) (nG_pos p x b).ne').congr_deriv
  unfold logGdd
  field_simp [(nG_pos p x b).ne'] <;>ring
theorem logState_jet {α t:ℝ}(p:0<sf α t)(s:ℝ)(x b:Charge):
    HasDerivAt (logState s α x b) (stateD α x b t) t:=by
  have g:=(((logG_jet p (x 0) (b 0)).const_add (4*log s)).add (logG_jet p (x 1) (b 1))).add (logG_jet p (x 2) (b 2))
  apply (((g.sub (((sf_jet α t).log p.ne').const_mul 2)).div_const 3)).congr_deriv
  unfold stateD;ring
theorem stateD_jet {α t:ℝ}(p:0<sf α t)(x b:Charge):
    HasDerivAt (stateD α x b) (stateDD α x b t) t:=by
  have g:=((logGd_jet p (x 0) (b 0)).add (logGd_jet p (x 1) (b 1))).add (logGd_jet p (x 2) (b 2))
  have a:HasDerivAt (fun z=>2*α/sf α z) (-2*α^2/sf α t^2) t:=by
    apply ((hasDerivAt_const t (2*α)).div (sf_jet α t) p.ne').congr_deriv
    ring
  apply (((g.sub a).div_const 3)).congr_deriv
  unfold stateDD;ring
theorem true_normal_jet {α t:ℝ}(p:0<sf α t)(s:ℝ)(x b:Charge):
    HasDerivAt (stateN s α x b) (stateN s α x b t*stateD α x b t) t:=by
  apply ((logState_jet p s x b).exp).congr_deriv
  unfold stateN;ring
theorem true_normal_hessian {α t:ℝ}(p:0<sf α t)(s:ℝ)(x b:Charge):
    HasDerivAt (deriv (stateN s α x b))
      (stateN s α x b t*(stateD α x b t^2+stateDD α x b t)) t:=by
  have ev:∀ᶠ z in 𝓝 t,0<sf α z:=(sf_jet α t).continuousAt.tendsto.eventually (eventually_gt_nhds p)
  have eq:deriv (stateN s α x b)=ᶠ[𝓝 t](fun z=>stateN s α x b z*stateD α x b z):=
    ev.mono (fun z zp=>(true_normal_jet zp s x b).deriv)
  apply (((true_normal_jet p s x b).fun_mul (stateD_jet p x b)).congr_of_eventuallyEq eq).congr_deriv
  ring
theorem physical_path_equality {s α t:ℝ}(sp:0<s)(p:0<sf α t)(x b:Charge):
    energy0 (s*sf α t) (fun i=>s*cf (x i) (b i) t)=stateN s α x b t:=by
  have eq(i:Fin 3):(s*sf α t)^2+(s*cf (x i) (b i) t)^2=s^2*nG α (x i) (b i) t:=by
    unfold nG;ring
  unfold energy0 stateN logState
  rw [eq 0,eq 1,eq 2,log_mul (sq_pos_of_pos sp).ne' (nG_pos p (x 0) (b 0)).ne',
    log_mul (sq_pos_of_pos sp).ne' (nG_pos p (x 1) (b 1)).ne',
    log_mul (sq_pos_of_pos sp).ne' (nG_pos p (x 2) (b 2)).ne',
    log_mul sp.ne' p.ne',log_pow]
  congr 1
  norm_num
  ring
def zsum(x y:Charge):ℝ:=x 0*y 0+x 1*y 1+x 2*y 2
def zdiag(x y:Charge):ℝ:=(1-x 0^2)*y 0^2+(1-x 1^2)*y 1^2+(1-x 2^2)*y 2^2
def schur(x y:Charge):ℝ:=2*zdiag x y+zsum x y^2
theorem logGd_zero(α x y:ℝ):
    logGd α x (α*x+(1+x^2)*y) 0=2*α+2*x*y:=by
  unfold logGd Gd nG sf cf
  simp only [zero_mul,add_zero]
  field_simp [show 1+x^2≠0 by positivity] <;>ring
theorem logGdd_zero(α x y:ℝ):
    logGdd α x (α*x+(1+x^2)*y) 0= -2*α^2-4*α*x*y+2*(1-x^2)*y^2:=by
  unfold logGdd Gd nG sf cf
  simp only [zero_mul,add_zero]
  field_simp [show 1+x^2≠0 by positivity] <;>ring
theorem full_square(α:ℝ)(x y:Charge):
    stateD α x (drift α x y) 0^2+stateDD α x (drift α x y) 0=
      (2*α/3+zsum x y/3)^2+schur x y/3:=by
  unfold stateD stateDD drift
  rw [logGd_zero,logGd_zero,logGd_zero,logGdd_zero,logGdd_zero,logGdd_zero]
  unfold sf schur zdiag zsum
  norm_num;ring
theorem true_full_hessian {s:ℝ}(sp:0<s)(α:ℝ)(x y:Charge):
    deriv (deriv (fun t=>energy0 (s*sf α t) (fun i=>s*cf (x i) (drift α x y i) t))) 0 =
      energy0 s (fun i=>s*x i)*((2*α/3+zsum x y/3)^2+schur x y/3):=by
  have p:0<sf α 0:=by norm_num [sf]
  have ev:∀ᶠ z in 𝓝 (0:ℝ),0<sf α z:=(sf_jet α 0).continuousAt.tendsto.eventually (eventually_gt_nhds p)
  have eq:(fun t=>energy0 (s*sf α t) (fun i=>s*cf (x i) (drift α x y i) t))=ᶠ[𝓝 (0:ℝ)]stateN s α x (drift α x y):=
    ev.mono (fun z zp=>physical_path_equality sp zp x (drift α x y))
  rw [eq.deriv.deriv_eq,(true_normal_hessian p s x (drift α x y)).deriv,full_square]
  rw [←physical_path_equality sp p x (drift α x y)]
  simp [sf,cf]
theorem tangent_bijection (α:ℝ)(x β:Charge):
    ∃! y:Charge,drift α x y=β:=by
  refine ⟨fun i=>(β i-α*x i)/(1+x i^2),?_,?_⟩
  · funext i;unfold drift;field_simp [show 1+x i^2≠0 by positivity];ring
  · intro y h
    funext i
    have e:=congrFun h i
    unfold drift at e
    apply (eq_div_iff (show 1+x i^2≠0 by positivity)).mpr
    linarith
#print axioms true_normal_hessian
#print axioms true_full_hessian
#print axioms tangent_bijection
end AdS5CFT4.Moduli.STU
