import AdS5CFT4.Moduli.TenS5ChiralHolomorphicSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHolomorphic
open Finset Complex AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB)
open AdS5CFT4.Moduli.TensorChiralSource (Slot6 slots6)
open scoped BigOperators
def qMat(A B:AData)(a b:Axis):ℂ:=∑z∈pairs,c3 A a z.1 z.2*c3 B b z.1 z.2
lemma actual_qdiag_good(A B:AData)(a:Axis):qMat A B a a=∑z∈good a a,c3 A a z.1 z.2*c3 B a z.1 z.2:=by
 unfold qMat good;rw [sum_filter];apply sum_congr rfl;intro z hz
 by_cases H:a≠z.1∧a≠z.2∧a≠z.1∧a≠z.2
 · simp [H]
 · have J:a=z.1∨a=z.2:=by by_cases E:a=z.1;exact Or.inl E;right;by_contra F;exact H ⟨E,F,E,F⟩
   have K:c3 A a z.1 z.2=0:=by rcases J with h|h <;>simp [c3,alpha,beta,ord,h]
   simp [H,K]
/-- Exact form-norm trace: each actual oriented triple has three
choices of radial anchor, signs cancelling in the bilinear pairing. -/
lemma actual_qtrace(A B:AData):(∑a:Axis,qMat A B a a)=3*slotPair (slotOmega A) (slotOmega B):=by
 simp_rw [actual_qdiag_good]
 let F (p:Anchor):ℂ:=c3 A p.1 p.2.1 p.2.2*c3 B p.1 p.2.1 p.2.2
 change (∑a:Axis,∑z∈good a a,F (a,z))=_
 have H:(∑p∈anchors,F p)=∑a:Axis,∑z∈good a a,F (a,z):=by
  exact Finset.sum_finset_product anchors (univ:Finset Axis) (fun a=>good a a) (fun p=>by simp [anchors])
 calc _=∑p∈anchors,F p:=H.symm
      _=∑p∈slotProd,F (anchor p):=by rw [←actual_anchor_image,sum_image actual_anchor_inj]
      _=∑p∈slotProd,slotOmega A p.1*slotOmega B p.1:=by
        apply sum_congr rfl;intro p h;exact actual_anchor_pair A B p h
      _=_:=by
        have E:(∑p∈slotProd,slotOmega A p.1*slotOmega B p.1)=∑S∈slots6,∑n:Fin 3,slotOmega A S*slotOmega B S:=by
          exact Finset.sum_finset_product slotProd slots6 (fun _=>(univ:Finset (Fin 3))) (fun p=>by unfold slotProd;exact Finset.mem_product)
        rw [E];unfold slotPair;rw [mul_sum]
        apply sum_congr rfl;intro S _;norm_num [Fin.sum_univ_succ] <;> ring
theorem actual_qtrace_zero(A B:AData):(∑a:Axis,qMat A B a a)=0:=by rw [actual_qtrace,actual_unbarred_ambient_zero];ring
def omega(A:AData)(y:Vec)(j k:Axis):ℂ:=∑a:Axis,(y a:ℂ)*c3 A a j k
lemma actual_omega_read(A:AData)(y:Vec)(j k:Axis):omega A y j k=(rA A y j k:ℂ)-I*(rB A y j k:ℂ):=by
 unfold omega c3 rA rB;push_cast
 have E (a:Axis):(y a:ℂ)*(I*(beta A a j k:ℂ))=I*((y a:ℂ)*(beta A a j k:ℂ)):=by ring
 simp_rw [mul_sub,E,sum_sub_distrib,←mul_sum]
def radialPair(A B:AData)(y:Vec):ℂ:=∑z∈pairs,omega A y z.1 z.2*omega B y z.1 z.2
def polyPair(Q:Axis→Axis→ℂ)(y z:Vec):ℂ:=∑a:Axis,∑b:Axis,(y a:ℂ)*(z b:ℂ)*Q a b
def poly(Q:Axis→Axis→ℂ)(y:Vec):ℂ:=polyPair Q y y
def pairTerm(A B:AData)(y:Vec)(a b:Axis)(z:Axis×Axis):ℂ:=(y a:ℂ)*(y b:ℂ)*(c3 A a z.1 z.2*c3 B b z.1 z.2)
lemma actual_pair_expand(A B:AData)(y:Vec)(z:Axis×Axis):omega A y z.1 z.2*omega B y z.1 z.2=∑a:Axis,∑b:Axis,pairTerm A B y a b z:=by
 unfold omega pairTerm;simp_rw [sum_mul,mul_sum]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
theorem actual_radial_poly(A B:AData)(y:Vec):radialPair A B y=poly (qMat A B) y:=by
 unfold radialPair poly polyPair;simp_rw [actual_pair_expand]
 calc _=∑a:Axis,∑z∈pairs,∑b:Axis,pairTerm A B y a b z:=sum_comm
      _=∑a:Axis,∑b:Axis,∑z∈pairs,pairTerm A B y a b z:=by apply sum_congr rfl;intro a _;exact sum_comm
      _=_:=by unfold pairTerm qMat;simp_rw [mul_sum]
#print axioms actual_qtrace
#print axioms actual_qtrace_zero
#print axioms actual_omega_read
#print axioms actual_radial_poly
end AdS5CFT4.Moduli.ChiralHolomorphic
