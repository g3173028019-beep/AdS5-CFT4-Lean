import AdS5CFT4.Localization.MassLocalPolynomial
/-! # Actual zero-first mass jets under finite Gram operations
For real functions differentiable on a neighborhood and with a true
second derivative at the conformal point, addition, multiplication and
division by a nonzero value preserve the vanishing first mass derivative.
These are derivative-of-derivative statements, not formal series.
-/
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal

structure EJet (f:ℝ→ℝ)(a:ℝ):Prop where
  near : ∀ᶠ m in 𝓝 (0:ℝ),DifferentiableAt ℝ f m
  first : HasDerivAt f 0 0
  second : HasDerivAt (deriv f) a 0

def HasJet(f:ℝ→ℝ):Prop:=∃a:ℝ,EJet f a

theorem jet_constant(c:ℝ):EJet (fun _↦c) 0:=by
  constructor
  · exact Eventually.of_forall (fun m↦differentiableAt_const _)
  · exact hasDerivAt_const _ _
  · rw [show deriv (fun _ : ℝ↦c)=(fun _↦0) from funext (fun m↦(hasDerivAt_const m c).deriv)]
    exact hasDerivAt_const _ _

theorem jet_add{f g:ℝ→ℝ}{a b:ℝ}(F:EJet f a)(G:EJet g b):EJet (fun m↦f m+g m) (a+b):=by
  constructor
  · filter_upwards [F.near,G.near] with m H J
    exact H.add J
  · simpa using F.first.fun_add G.first
  · have E:deriv (fun m↦f m+g m)=ᶠ[𝓝 (0:ℝ)](fun m↦deriv f m+deriv g m):=by
      filter_upwards [F.near,G.near] with m H J
      exact deriv_fun_add H J
    exact (F.second.fun_add G.second).congr_of_eventuallyEq E

theorem jet_neg{f:ℝ→ℝ}{a:ℝ}(F:EJet f a):EJet (fun m↦-f m) (-a):=by
  constructor
  · exact F.near.mono (fun _ H↦H.neg)
  · simpa using F.first.fun_neg
  · have E:deriv (fun m↦-f m)=ᶠ[𝓝 (0:ℝ)](fun m↦-deriv f m):=by
      filter_upwards [F.near] with m H
      exact H.hasDerivAt.fun_neg.deriv
    exact F.second.fun_neg.congr_of_eventuallyEq E

theorem jet_sub{f g:ℝ→ℝ}{a b:ℝ}(F:EJet f a)(G:EJet g b):EJet (fun m↦f m-g m) (a-b):=by
  simpa only [sub_eq_add_neg] using jet_add F (jet_neg G)

theorem jet_mul{f g:ℝ→ℝ}{a b:ℝ}(F:EJet f a)(G:EJet g b):
    EJet (fun m↦f m*g m) (a*g 0+f 0*b):=by
  constructor
  · filter_upwards [F.near,G.near] with m H J
    exact H.mul J
  · simpa using F.first.fun_mul G.first
  · have E:deriv (fun m↦f m*g m)=ᶠ[𝓝 (0:ℝ)](fun m↦deriv f m*g m+f m*deriv g m):=by
      filter_upwards [F.near,G.near] with m H J
      exact deriv_fun_mul H J
    have D:=(F.second.fun_mul G.first).fun_add (F.first.fun_mul G.second)
    simpa only [F.first.deriv,G.first.deriv,zero_mul,mul_zero,zero_add,add_zero] using D.congr_of_eventuallyEq E

theorem jet_inv{f:ℝ→ℝ}{a:ℝ}(F:EJet f a)(H:f 0≠0):
    EJet (fun m↦1/f m) (-a/(f 0)^2):=by
  constructor
  · filter_upwards [F.near,F.first.continuousAt.eventually_ne H] with m D P
    exact ((hasDerivAt_const m (1:ℝ)).fun_div D.hasDerivAt P).differentiableAt
  · simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div F.first H
  · have E:deriv (fun m↦1/f m)=ᶠ[𝓝 (0:ℝ)](fun m↦(-deriv f m)/(f m)^2):=by
      filter_upwards [F.near,F.first.continuousAt.eventually_ne H] with m D P
      rw [((hasDerivAt_const m (1:ℝ)).fun_div D.hasDerivAt P).deriv]
      ring
    have D:=F.second.neg.fun_div (F.first.pow 2) (pow_ne_zero _ H)
    apply (D.congr_of_eventuallyEq E).congr_deriv
    simp only [Pi.pow_apply,mul_zero,sub_zero]
    field_simp [H] <;> ring

theorem jet_div{f g:ℝ→ℝ}{a b:ℝ}(F:EJet f a)(G:EJet g b)(H:g 0≠0):
    EJet (fun m↦f m/g m) (a/g 0-f 0*b/(g 0)^2):=by
  convert jet_mul F (jet_inv G H) using 1
  · funext m;ring
  · ring

theorem jet_sum{ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(a:ι→ℝ)
    (H:∀i∈S,EJet (f i) (a i)):EJet (fun m↦∑i∈S,f i m) (∑i∈S,a i):=by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using jet_constant 0
  | insert i T I ih =>
    simp only [sum_insert I]
    apply jet_add (H i (mem_insert_self _ _))
    exact ih (fun j J↦H j (mem_insert_of_mem J))

theorem hasJet_add{f g:ℝ→ℝ}(F:HasJet f)(G:HasJet g):HasJet (fun m↦f m+g m):=by
  obtain ⟨a,A⟩:=F
  obtain ⟨b,B⟩:=G
  exact ⟨_,jet_add A B⟩
theorem hasJet_mul{f g:ℝ→ℝ}(F:HasJet f)(G:HasJet g):HasJet (fun m↦f m*g m):=by
  obtain ⟨a,A⟩:=F
  obtain ⟨b,B⟩:=G
  exact ⟨_,jet_mul A B⟩
theorem hasJet_sum{ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(H:∀i∈S,HasJet (f i)):
    HasJet (fun m↦∑i∈S,f i m):=by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simpa using jet_constant 0⟩
  | insert i T I ih =>
    simp only [sum_insert I]
    apply hasJet_add (H i (mem_insert_self _ _))
    exact ih (fun j J↦H j (mem_insert_of_mem J))

theorem hasJet_prod{ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(H:∀i∈S,HasJet (f i)):
    HasJet (fun m↦∏i∈S,f i m):=by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simpa using jet_constant 1⟩
  | insert i T I ih =>
    simp only [prod_insert I]
    apply hasJet_mul (H i (mem_insert_self _ _))
    exact ih (fun j J↦H j (mem_insert_of_mem J))

theorem local_jet{N:ℕ}(p:Poly N)(s:ℝ):EJet (localMoment p s) (localCurvature p s):=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have P:MassHessian.Z N s 0≠0:=by rw [MassHessian.Z_zero];exact (partition_pos N).ne'
  constructor
  · filter_upwards [Ioo_mem_nhds H.1 H.2,(MassHessian.dZ N s H).continuousAt.eventually_ne P] with m D J
    exact (expect_derivative (polynomial p) s D J).differentiableAt
  · exact (polynomial_mass_jets p s).1
  · exact (polynomial_mass_jets p s).2

#print axioms jet_mul
#print axioms jet_div
#print axioms local_jet
end AdS5CFT4.Localization.MassLocal
