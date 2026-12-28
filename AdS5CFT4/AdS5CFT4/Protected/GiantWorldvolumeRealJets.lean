import Mathlib

/-! A second-order real directional jet with the actual first and
second derivatives, plus nearby differentiability. These are the
coefficient conventions f(0), f'(0), f''(0)/2. The calculus is
adapted from the project's independent complex `SUSY.Blocks.Jet`,
including the crucial eventual differentiability requirement, and
specialized to real DBI/induced metric operations. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Filter
open scoped Topology

structure Data where
 a : ℝ
 b : ℝ
 c : ℝ

def jconst(c:ℝ):Data:=⟨c,0,0⟩
def jadd(u v:Data):Data:=⟨u.a+v.a,u.b+v.b,u.c+v.c⟩
def jneg(u:Data):Data:=⟨-u.a,-u.b,-u.c⟩
def jsub(u v:Data):Data:=jadd u (jneg v)
def jmul(u v:Data):Data:=⟨u.a*v.a,u.b*v.a+u.a*v.b,u.c*v.a+u.b*v.b+u.a*v.c⟩
def jinv(u:Data):Data:=⟨u.a⁻¹,-u.b/u.a^2,u.b^2/u.a^3-u.c/u.a^2⟩
def jsqrt(u:Data):Data:=⟨sqrt u.a,u.b/(2*sqrt u.a),u.c/(2*sqrt u.a)-u.b^2/(8*(sqrt u.a)^3)⟩

structure Jet (f:ℝ→ℝ)(u:Data):Prop where
 val:f 0=u.a
 first:HasDerivAt f u.b 0
 second:HasDerivAt (deriv f) (2*u.c) 0
 near:∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ f t

theorem jet_const(c:ℝ):Jet (fun _=>c) (jconst c):=by
 refine ⟨rfl,hasDerivAt_const _ _,?_,Eventually.of_forall (fun _=>differentiableAt_const _)⟩
 simpa [jconst] using (hasDerivAt_const (𝕜:=ℝ) (0:ℝ) (0:ℝ))

theorem jet_id:Jet (fun t:ℝ=>t) ⟨0,1,0⟩:=by
 refine ⟨rfl,hasDerivAt_id _,?_,Eventually.of_forall (fun _=>differentiableAt_id)⟩
 simpa using (hasDerivAt_const (𝕜:=ℝ) (0:ℝ) (1:ℝ))

theorem jet_add{f g:ℝ→ℝ}{u v:Data}(F:Jet f u)(G:Jet g v):Jet (fun t=>f t+g t) (jadd u v):=by
 refine ⟨by simp [jadd,F.val,G.val],F.first.add G.first,?_,?_⟩
 · have H:deriv (fun t=>f t+g t)=ᶠ[𝓝 (0:ℝ)] (fun t=>deriv f t+deriv g t):=by
    filter_upwards [F.near,G.near] with t hf hg using deriv_add hf hg
   apply ((F.second.add G.second).congr_of_eventuallyEq H).congr_deriv
   simp only [jadd];ring
 · filter_upwards [F.near,G.near] with t hf hg using hf.add hg

theorem jet_neg{f:ℝ→ℝ}{u:Data}(F:Jet f u):Jet (fun t=>-f t) (jneg u):=by
 refine ⟨by simp [jneg,F.val],F.first.neg,?_,?_⟩
 · have H:deriv (fun t=>-f t)=ᶠ[𝓝 (0:ℝ)] (fun t=>-deriv f t):=by
    filter_upwards [F.near] with t ht using ht.hasDerivAt.neg.deriv
   apply (F.second.neg.congr_of_eventuallyEq H).congr_deriv
   simp [jneg] <;>ring
 · exact F.near.mono fun t ht=>ht.neg

theorem jet_sub{f g:ℝ→ℝ}{u v:Data}(F:Jet f u)(G:Jet g v):Jet (fun t=>f t-g t) (jsub u v):=by
 simpa [jsub,sub_eq_add_neg] using jet_add F (jet_neg G)

theorem jet_mul{f g:ℝ→ℝ}{u v:Data}(F:Jet f u)(G:Jet g v):Jet (fun t=>f t*g t) (jmul u v):=by
 refine ⟨by simp [jmul,F.val,G.val],?_,?_,?_⟩
 · have H:=F.first.mul G.first
   rw [F.val,G.val] at H
   exact H
 · have D:HasDerivAt (fun t=>deriv f t*g t+f t*deriv g t)
    (2*u.c*g 0+deriv f 0*v.b+(u.b*deriv g 0+f 0*(2*v.c))) 0:=(F.second.mul G.first).add (F.first.mul G.second)
   have H:deriv (fun t=>f t*g t)=ᶠ[𝓝 (0:ℝ)] (fun t=>deriv f t*g t+f t*deriv g t):=by
    filter_upwards [F.near,G.near] with t hf hg using deriv_mul hf hg
   apply (D.congr_of_eventuallyEq H).congr_deriv
   rw [F.first.deriv,G.first.deriv,F.val,G.val]
   simp only [jmul];ring
 · filter_upwards [F.near,G.near] with t hf hg using hf.mul hg

theorem jet_inv{f:ℝ→ℝ}{u:Data}(F:Jet f u)(hn:u.a≠0):Jet (fun t=>(f t)⁻¹) (jinv u):=by
 have h:f 0≠0:=by rwa [F.val]
 have nz:∀ᶠ t in 𝓝 (0:ℝ),f t≠0:=F.first.continuousAt.eventually_ne h
 refine ⟨by simp [jinv,F.val],?_,?_,?_⟩
 · have H:=F.first.inv h
   rw [F.val] at H
   exact H
 · have H:deriv (fun t=>(f t)⁻¹)=ᶠ[𝓝 (0:ℝ)] (fun t=>-(deriv f t)/(f t)^2):=by
    filter_upwards [F.near,nz] with t ht hn using (ht.hasDerivAt.inv hn).deriv
   have D:=((F.second.neg).div (F.first.pow 2) (pow_ne_zero _ h))
   apply (D.congr_of_eventuallyEq H).congr_deriv
   simp only [Pi.neg_apply,Pi.pow_apply]
   rw [F.first.deriv,F.val]
   simp only [jinv,Nat.reduceSub,pow_one]
   field_simp [hn] <;>ring
 · filter_upwards [F.near,nz] with t ht hx using ht.inv hx

theorem jet_congr{f g:ℝ→ℝ}{u:Data}(F:Jet f u)(h:f=ᶠ[𝓝 (0:ℝ)]g):Jet g u:=by
 have H:deriv f=ᶠ[𝓝 (0:ℝ)]deriv g:=h.deriv
 refine ⟨(h.eq_of_nhds.symm).trans F.val,F.first.congr_of_eventuallyEq h.symm,F.second.congr_of_eventuallyEq H.symm,?_⟩
 filter_upwards [F.near,h.eventuallyEq_nhds] with t ht he
 exact ht.congr_of_eventuallyEq he.symm

#print axioms jet_mul
#print axioms jet_inv
end AdS5CFT4.Protected.GiantFluct
