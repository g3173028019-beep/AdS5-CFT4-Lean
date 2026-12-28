import AdS5CFT4.SUSY.LogFourthCumulant
/-! The fourth derivative of a quotient's logarithm is the
difference of the actual fourth logarithmic cumulants. A local
neighborhood chain of actual derivatives is sufficient; no
unproved continuity of the highest derivative is needed. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson

private theorem quotient_jet{f g:ℝ→ℝ}{y df dg:ℝ}
    (F:HasDerivAt f df y)(G:HasDerivAt g dg y)(H:g y≠0):
    HasDerivAt (fun z↦f z/g z) (df/g y-(f y/g y)*(dg/g y)) y:=by
  apply (F.fun_div G H).congr_deriv
  field_simp
  <;>ring

theorem log_chain{f f1 f2 f3 f4:ℝ→ℝ}{x:ℝ}
    (D:∀ᶠ y in 𝓝 x,HasDerivAt f (f1 y) y ∧ HasDerivAt f1 (f2 y) y ∧
      HasDerivAt f2 (f3 y) y ∧ HasDerivAt f3 (f4 y) y ∧ f y≠0):
    ∃ g1 g2 g3:ℝ→ℝ,∀ᶠ y in 𝓝 x,
      HasDerivAt (fun z↦log (f z)) (g1 y) y ∧
      HasDerivAt g1 (g2 y) y ∧ HasDerivAt g2 (g3 y) y ∧ DifferentiableAt ℝ g3 y:=by
  let q1:=fun y↦f1 y/f y
  let q2:=fun y↦f2 y/f y
  let q3:=fun y↦f3 y/f y
  let t2:=fun y↦q2 y-q1 y^2
  let t3:=fun y↦q3 y-3*q1 y*q2 y+2*q1 y^3
  refine ⟨q1,t2,t3,?_⟩
  filter_upwards [D] with y d
  have A:=quotient_jet d.2.1 d.1 d.2.2.2.2
  have B:=quotient_jet d.2.2.1 d.1 d.2.2.2.2
  have C:=quotient_jet d.2.2.2.1 d.1 d.2.2.2.2
  change HasDerivAt q1 (q2 y-q1 y*q1 y) y at A
  change HasDerivAt q2 (q3 y-q2 y*q1 y) y at B
  change HasDerivAt q3 _ y at C
  refine ⟨d.1.log d.2.2.2.2, A.congr_deriv (by unfold t2;ring),?_,?_⟩
  · apply (B.fun_sub (A.pow 2)).congr_deriv
    unfold t3
    ring
  · unfold t3
    exact ((C.fun_sub ((A.const_mul 3).fun_mul B)).fun_add ((A.pow 3).const_mul 2)).differentiableAt

def JetNeighborhood(f f1 f2 f3 f4:ℝ→ℝ)(x:ℝ):Prop:=
  ∀ᶠ y in 𝓝 x,HasDerivAt f (f1 y) y ∧ HasDerivAt f1 (f2 y) y ∧
    HasDerivAt f2 (f3 y) y ∧ HasDerivAt f3 (f4 y) y ∧ f y≠0

theorem log_ratio_fourth{f f1 f2 f3 f4 g g1 g2 g3 g4:ℝ→ℝ}{x:ℝ}
    (F:JetNeighborhood f f1 f2 f3 f4 x)(G:JetNeighborhood g g1 g2 g3 g4 x):
    iteratedDeriv 4 (fun y↦log (f y/g y)) x=
      iteratedDeriv 4 (fun y↦log (f y)) x-iteratedDeriv 4 (fun y↦log (g y)) x:=by
  obtain ⟨a1,a2,a3,A⟩:=log_chain F
  obtain ⟨b1,b2,b3,B⟩:=log_chain G
  have Q:(fun y↦log (f y/g y))=ᶠ[𝓝 x](fun y↦log (f y)-log (g y)):=by
    filter_upwards [F,G] with y p q
    exact log_div p.2.2.2.2 q.2.2.2.2
  have da1:deriv (fun y↦log (f y))=ᶠ[𝓝 x] a1:=by
    filter_upwards [A] with y d;exact d.1.deriv
  have da2:deriv (deriv (fun y↦log (f y)))=ᶠ[𝓝 x] a2:=by
    apply da1.deriv.trans
    filter_upwards [A] with y d;exact d.2.1.deriv
  have da3:deriv (deriv (deriv (fun y↦log (f y))))=ᶠ[𝓝 x] a3:=by
    apply da2.deriv.trans
    filter_upwards [A] with y d;exact d.2.2.1.deriv
  have db1:deriv (fun y↦log (g y))=ᶠ[𝓝 x] b1:=by
    filter_upwards [B] with y d;exact d.1.deriv
  have db2:deriv (deriv (fun y↦log (g y)))=ᶠ[𝓝 x] b2:=by
    apply db1.deriv.trans
    filter_upwards [B] with y d;exact d.2.1.deriv
  have db3:deriv (deriv (deriv (fun y↦log (g y))))=ᶠ[𝓝 x] b3:=by
    apply db2.deriv.trans
    filter_upwards [B] with y d;exact d.2.2.1.deriv
  have E1:deriv (fun y↦log (f y)-log (g y))=ᶠ[𝓝 x](fun y↦a1 y-b1 y):=by
    filter_upwards [A,B] with y d e
    exact (d.1.fun_sub e.1).deriv
  have E2:deriv (deriv (fun y↦log (f y)-log (g y)))=ᶠ[𝓝 x](fun y↦a2 y-b2 y):=by
    apply E1.deriv.trans
    filter_upwards [A,B] with y d e
    exact (d.2.1.fun_sub e.2.1).deriv
  have E3:deriv (deriv (deriv (fun y↦log (f y)-log (g y))))=ᶠ[𝓝 x](fun y↦a3 y-b3 y):=by
    apply E2.deriv.trans
    filter_upwards [A,B] with y d e
    exact (d.2.2.1.fun_sub e.2.2.1).deriv
  rw [Q.iteratedDeriv_eq 4]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [E3.deriv_eq,da3.deriv_eq,db3.deriv_eq]
  exact deriv_fun_sub A.self_of_nhds.2.2.2 B.self_of_nhds.2.2.2

#print axioms log_ratio_fourth
end AdS5CFT4.Localization.MassWilson
