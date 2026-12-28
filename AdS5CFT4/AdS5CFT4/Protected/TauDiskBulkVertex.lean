import AdS5CFT4.Protected.TauDiskVertex
import AdS5CFT4.Protected.DerivativeContactBulk
import AdS5CFT4.Protected.BulkSourceNormalization

/-! The actual scalar quartic contact evaluation at a Poincare AdS5 point
using four independently varying smooth Δ=4 source legs. The real
derivatives and inverse metric are precisely those in the checked
two-derivative Witten contact module. The sign is the coefficient in
the original Lorentzian sigma Lagrangian evaluated on the Euclidean
kernels; this does not assert the full Euclidean generating functional,
graviton exchange, complete interacting N=4 SYM or any loop result. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk.Four
open AdS5CFT4.Protected.Witten
open Contact Contact.Four Finset MeasureTheory Filter
open scoped BigOperators
def bulkMetric(z:ℝ):Metric 5:=fun i j=>if i=j then z^2 else 0
def leg(a:Witten.E4)(P:Point 4):ℝ:=Kraw 4 P.1 P.2 a
def jet(a:Witten.E4)(P:Point 4):Fin 5→ℂ:=Fin.cases
  ((deriv (fun z=>Kraw 4 z P.2 a) P.1:ℝ):ℂ)
  (fun i:Fin 4=>((deriv (fun t=>Kraw 4 P.1 (P.2+step i t) a) 0:ℝ):ℂ))
lemma actual_grad_pair (a b:Witten.E4)(P:Point 4):
    kineticC (bulkMetric P.1) (jet a P) (jet b P)=(Derivative.dot 4 4 P.1 P.2 a b:ℂ):=by
  unfold kineticC
  have H(i:Fin 5):(∑j:Fin 5,(bulkMetric P.1 i j:ℂ)*jet a P i*jet b P j)=
      (P.1:ℂ)^2*jet a P i*jet b P i:=by
    rw [sum_eq_single i]
    · simp [bulkMetric]
    · intro j hj d; simp [bulkMetric,d.symm]
    · simp
  simp_rw [H]
  unfold Derivative.dot jet
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ]
  push_cast
  simp only [mul_assoc,←mul_sum]
  ring
def localContact(a b c d:Witten.E4)(P:Point 4):ℂ:=
  ((P.1^(-(5:ℝ)):ℝ):ℂ)*diff4
      (chargedPath (bulkMetric P.1) (leg a P) (leg b P) (leg c P) (leg d P)
      (jet a P) (jet b P) (jet c P) (jet d P))
theorem actual_contact_density (a b c d:Witten.E4)(P:Point 4):
    localContact a b c d P=
      ((-4*(Derivative.vertex 4 a b c d P+Derivative.vertex 4 a b d c P+
          Derivative.vertex 4 b a c d P+Derivative.vertex 4 b a d c P):ℝ):ℂ):=by
  unfold localContact
  rw [physical_four_vertex]
  simp only [actual_grad_pair]
  unfold leg Derivative.vertex
  push_cast
  ring
def bulkContact(a b c d:Witten.E4):ℝ:=∫ P,(localContact a b c d P).re ∂halfSpace 4
lemma vertex_integrable {a b c d:Witten.E4}(h:separated a b c d):
    Integrable (Derivative.vertex 4 a b c d) (halfSpace 4):=by
  have H:1<(4:ℝ):=by norm_num
  have E:=((integrable_four H h).sub ((Derivative.corr_integrable H h).const_mul 2)).const_mul (4^2:ℝ)
  apply E.congr
  filter_upwards [Derivative.positive_height] with P hz
  exact (Derivative.vertex_eq 4 a b c d hz).symm
lemma sep_abdc {a b c d:Witten.E4}(h:separated a b c d):separated a b d c:=
    ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.symm⟩
lemma sep_bacd {a b c d:Witten.E4}(h:separated a b c d):separated b a c d:=
    ⟨h.1.symm,h.2.2.2.1,h.2.2.2.2.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩
lemma sep_badc {a b c d:Witten.E4}(h:separated a b c d):separated b a d c:=sep_abdc (sep_bacd h)
theorem original_integrated_vertices {a b c d:Witten.E4}(h:separated a b c d):
    bulkContact a b c d=-4*((∫ P,Derivative.vertex 4 a b c d P ∂halfSpace 4)+
       (∫ P,Derivative.vertex 4 a b d c P ∂halfSpace 4)+
       (∫ P,Derivative.vertex 4 b a c d P ∂halfSpace 4)+
       (∫ P,Derivative.vertex 4 b a d c P ∂halfSpace 4)):=by
  unfold bulkContact
  simp_rw [actual_contact_density,Complex.ofReal_re]
  rw [integral_const_mul]
  have i1:=vertex_integrable h
  have i2:=vertex_integrable (sep_abdc h)
  have i3:=vertex_integrable (sep_bacd h)
  have i4:=vertex_integrable (sep_badc h)
  have E4:=integral_add ((i1.add i2).add i3) i4
  have E3:=integral_add (i1.add i2) i3
  have E2:=integral_add i1 i2
  simp only [Pi.add_apply] at E4 E3 E2
  rw [E4,E3,E2]
/-- Independent source normalization for each of four scalar legs. -/
theorem unit_dirichlet_prefactor:(kernelMass 4 4)⁻¹=6/Real.pi^2:=by
  rw [source_prefactor (by norm_num:2<(4:ℝ))]
  norm_num
#print axioms actual_contact_density
#print axioms original_integrated_vertices
end AdS5CFT4.Protected.Tau.Disk.Four
