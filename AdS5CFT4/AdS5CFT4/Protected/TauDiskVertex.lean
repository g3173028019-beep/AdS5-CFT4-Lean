import AdS5CFT4.Protected.TauDiskQuartic

/-! Genuine four-source coefficient of the nonlinear IIB disk sigma
action. The two complex-conjugate variables are polarized independently
while extracting the amplitude, not identified with unrelated new
physical fields. The alternating finite difference extracts the exact
multiaffine monomial of the actual homogeneous quartic polynomial;
there are four crossed derivative pairs and no same-charge pair. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk
open Complex Finset
open scoped BigOperators
lemma kineticC_add_left{n:ℕ}(g:Metric n)(v u w:Fin n→ℂ):
    kineticC g (v+u) w=kineticC g v w+kineticC g u w:=by
  unfold kineticC
  simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib]
lemma kineticC_add_right{n:ℕ}(g:Metric n)(v u w:Fin n→ℂ):
    kineticC g v (u+w)=kineticC g v u+kineticC g v w:=by
  unfold kineticC
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
lemma kineticC_scale_left{n:ℕ}(g:Metric n)(v w:Fin n→ℂ)(s:ℂ):
    kineticC g (s • v) w=s*kineticC g v w:=by
  unfold kineticC
  simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
lemma kineticC_scale_right{n:ℕ}(g:Metric n)(v w:Fin n→ℂ)(s:ℂ):
    kineticC g v (s • w)=s*kineticC g v w:=by
  unfold kineticC
  simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
def chargedPath{n:ℕ}(g:Metric n)(a b c d:ℂ)(va vb vc vd:Fin n→ℂ)
    (s t u v:ℂ):ℂ:=
    quarticC g (s*a+t*b) (u*c+v*d) (s • va+t • vb) (u • vc+v • vd)
def diff2(F:ℂ→ℂ→ℂ):ℂ:=F 1 1-F 1 0-F 0 1+F 0 0
def diff4(F:ℂ→ℂ→ℂ→ℂ→ℂ):ℂ:=diff2 (fun s t=>diff2 (F s t))
/-- Exact four-source mixed coefficient, before doing any spacetime
integrals or Mellin transform. -/
theorem physical_four_vertex{n:ℕ}(g:Metric n)(a b c d:ℂ)(va vb vc vd:Fin n→ℂ):
    diff4 (chargedPath g a b c d va vb vc vd)=
       -4*(a*c*kineticC g vb vd+a*d*kineticC g vb vc+
         b*c*kineticC g va vd+b*d*kineticC g va vc):=by
  unfold diff4 diff2 chargedPath quarticC
  simp only [kineticC_add_left,kineticC_add_right,kineticC_scale_left,kineticC_scale_right]
  ring
/-- The common fourth-order coefficient is invariant under exchanging
the two same-charge external fields. -/
theorem same_charge_exchange{n:ℕ}(g:Metric n)(a b c d:ℂ)(va vb vc vd:Fin n→ℂ):
    diff4 (chargedPath g a b c d va vb vc vd)=diff4 (chargedPath g b a c d vb va vc vd):=by
  rw [physical_four_vertex,physical_four_vertex];ring
#print axioms physical_four_vertex
end AdS5CFT4.Protected.Tau.Disk
