import AdS5CFT4.Moduli.RGWallEinstein
/-! The holographic Einstein c-theorem also follows directly from
null convergence for general matter, not only canonical scalars. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall
open Real Filter Set Ix
open scoped Topology BigOperators
def form(H:Ix→Ix→ℝ)(v:Ix→ℝ):ℝ:=sum5 (fun a=>sum5 (fun c=>v a*H a c*v c))
def drdr(a c:Ix):ℝ:=if a=r∧c=r then 1 else 0
theorem radial_form(v:Ix→ℝ):form drdr v=v r^2:=by simp [form,sum5,drdr];ring
theorem sum5_add(f g:Ix→ℝ):sum5 (fun i=>f i+g i)=sum5 f+sum5 g:=by
  unfold sum5;rw [Finset.sum_add_distrib];ring
theorem sum5_scale(f:Ix→ℝ)(a:ℝ):sum5 (fun i=>a*f i)=a*sum5 f:=by
  unfold sum5;rw [←Finset.mul_sum];ring
theorem form_linear(H K:Ix→Ix→ℝ)(f g:ℝ)(v:Ix→ℝ):
    form (fun a c=>f*H a c+g*K a c) v=f*form H v+g*form K v:=by
  have e(a c:Ix):v a*(f*H a c+g*K a c)*v c=f*(v a*H a c*v c)+g*(v a*K a c*v c):=by ring
  unfold form;simp_rw [e,sum5_add,sum5_scale]
theorem null_split(A d dd:ℝ)(a c:Ix):
    ricciComp A d dd a c= -(dd+4*d^2)*metric A a c-3*dd*drdr a c:=by
  cases a <;>cases c <;>simp [ricciComp,metric,drdr]
  · ring
  · split_ifs <;>ring
def outgoing(A:ℝ):Ix→ℝ
  | r=>1
  | b i=>if i=0 then exp (-A) else 0
theorem outgoing_null(A:ℝ):form (metric A) (outgoing A)=0:=by
  unfold form sum5
  simp [metric,outgoing,eta,ite_mul,mul_ite]
  have e:exp (-A)*exp (2*A)*exp (-A)=1:=by rw [←exp_add,←exp_add,show -A+2*A+ -A=0 by ring,exp_zero]
  linear_combination -e
theorem null_contraction(A d dd:ℝ)(v:Ix→ℝ)(null:form (metric A) v=0):
    form (ricciComp A d dd) v= -3*dd*(v r)^2:=by
  have eq:(ricciComp A d dd)=(fun a c=> -(dd+4*d^2)*metric A a c+(-3*dd)*drdr a c):=by
    funext a c;rw [null_split];ring
  rw [eq,form_linear,null,radial_form];ring
theorem actual_NEC {A D:ℝ→ℝ}{u dd:ℝ}
    (h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u):
    (∀v:Ix→ℝ,form (metric (A u)) v=0→0≤form (ricci A u) v) ↔ dd≤0:=by
  have eq:ricci A u=ricciComp (A u) (D u) dd:=funext (fun a=>funext (fun b=>actual_ricci h hu hD a b))
  rw [eq]
  constructor
  · intro n
    have e:=n _ (outgoing_null (A u))
    rw [null_contraction _ _ _ _ (outgoing_null _)] at e
    simp [outgoing] at e;linarith
  · intro ddn v hn
    rw [null_contraction _ _ _ _ hn]
    exact mul_nonneg (by linarith) (sq_nonneg _)
theorem c_from_NEC {A D:ℝ→ℝ}{u dd G:ℝ}(Gp:0<G)(dp:0<D u)
    (h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)
    (nec:∀v:Ix→ℝ,form (metric (A u)) v=0→0≤form (ricci A u) v):
    0≤deriv (fun t=>cfun G (D t)) u:=by
  have ddn:dd≤0:=(actual_NEC h hu hD).mp nec
  have d:HasDerivAt (fun t=>cfun G (D t)) (-3*π*dd/(8*G*(D u)^4)) u:=by
    apply ((hasDerivAt_const u (π/(8*G))).div (hD.pow 3) (pow_ne_zero _ dp.ne')).congr_deriv
    simp only [Pi.pow_apply];field_simp [Gp.ne',dp.ne'] <;>ring
  rw [d.deriv]
  exact div_nonneg (by nlinarith [pi_pos,mul_nonneg pi_pos.le (neg_nonneg.mpr ddn)]) (by positivity)
#print axioms actual_NEC
#print axioms c_from_NEC
end AdS5CFT4.Moduli.RGWall
