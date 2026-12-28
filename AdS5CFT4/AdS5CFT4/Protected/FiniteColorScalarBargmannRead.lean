import AdS5CFT4.Protected.FiniteColorBPSOPESuppression
import AdS5CFT4.Perturbative.HolomorphicFtermVertex
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed
open AdS5CFT4.SUSY
open scoped Classical BigOperators
variable {K N:ℕ}
abbrev ScalarPoly(K N:ℕ):=MvPolynomial (Color K N) ℂ
def scalarBargmannRead(K N:ℕ):Mix K 0 N→ₗ[ℂ]ScalarPoly K N:=
 Finsupp.lsum ℂ (fun t:Occ K N=>(monomial t).comp (DerivativeFermion.gramRight (1:F 0 N)))
lemma scalar_bargmann_single(t:Occ K N)(u:F 0 N):
 scalarBargmannRead K N (Finsupp.single t u)=monomial t (DerivativeFermion.gram 1 u):=by
 rw [scalarBargmannRead,Finsupp.lsum_single];rfl
lemma scalar_bargmann_create(p:Color K N)(v:Mix K 0 N):
 scalarBargmannRead K N (BC p v)=X p*scalarBargmannRead K N v:=by
 have E:(scalarBargmannRead K N).comp (BC p)=(LinearMap.mulLeft ℂ (X p:ScalarPoly K N)).comp (scalarBargmannRead K N):=by
   apply Finsupp.lhom_ext;intro t u
   change scalarBargmannRead K N (BC p (Finsupp.single t u))=X p*scalarBargmannRead K N (Finsupp.single t u)
   rw [BC_single,scalar_bargmann_single,scalar_bargmann_single,X,monomial_mul_monomial,one_mul]
   rw [up,add_comm]
 exact LinearMap.congr_fun E v
lemma scalar_bargmann_remove(p:Color K N)(v:Mix K 0 N):
 scalarBargmannRead K N (BA p v)=pderiv p (scalarBargmannRead K N v):=by
 have E:(scalarBargmannRead K N).comp (BA p)=(pderiv p).toLinearMap.comp (scalarBargmannRead K N):=by
   apply Finsupp.lhom_ext;intro t u
   change scalarBargmannRead K N (BA p (Finsupp.single t u))=pderiv p (scalarBargmannRead K N (Finsupp.single t u))
   rw [BA_single,map_smul,scalar_bargmann_single,scalar_bargmann_single,pderiv_monomial]
   change (t p:ℂ) • monomial (t-Finsupp.single p 1) (DerivativeFermion.gram 1 u)=_
   rw [←(monomial (t-Finsupp.single p 1)).map_smul,smul_eq_mul,mul_comm]
 exact LinearMap.congr_fun E v
lemma scalar_bargmann_vacuum(K N:ℕ):scalarBargmannRead K N (vacuum K 0 N)=1:=by
 rw [vacuum,scalar_bargmann_single,←empty_fermion_basis,DerivativeFermion.gram_basis,if_pos rfl]
 simp [DerivativeFermion.packetWeight]
def scalarFlavor {K:ℕ}:Label K 0→Fin K:=Sum.elim id Fin.elim0
lemma scalar_flavor_read(a:Label K 0):Sum.inl (scalarFlavor a)=a:=by cases a with |inl a=>rfl |inr a=>exact Fin.elim0 a
lemma scalar_bargmann_mode_create(a:Label K 0)(r:Fin N×Fin N)(v:Mix K 0 N):
 scalarBargmannRead K N (create (a,r) v)=X (scalarFlavor a,r)*scalarBargmannRead K N v:=by
 cases a with
 |inl a=>exact scalar_bargmann_create (a,r) v
 |inr a=>exact Fin.elim0 a
lemma scalar_bargmann_mode_remove(a:Label K 0)(r:Fin N×Fin N)(v:Mix K 0 N):
 scalarBargmannRead K N (remove (a,r) v)=pderiv (scalarFlavor a,r) (scalarBargmannRead K N v):=by
 cases a with
 |inl a=>exact scalar_bargmann_remove (a,r) v
 |inr a=>exact Fin.elim0 a
lemma scalar_bargmann_word(w:Word K 0 N):scalarBargmannRead K N (wordState w)=(w.map (fun x=>X (scalarFlavor x.1,x.2))).prod:=by
 induction w with
 |nil=>exact scalar_bargmann_vacuum K N
 |cons x w IH=>rcases x with ⟨a,r⟩;simp only [wordState,scalar_bargmann_mode_create,IH,List.map_cons,List.prod_cons]
lemma scalar_bargmann_trace{n:ℕ}(a:Fin n→Label K 0)(s:P n):
 scalarBargmannRead K N (permTrace (N:=N) a s)=traceLiteral (N:=N) (scalarFlavor∘a) s:=by
 unfold permTrace traceLiteral
 rw [map_sum]
 apply sum_congr rfl;intro u _
 rw [scalar_bargmann_word]
 simp [colorWord,List.map_ofFn,List.prod_ofFn,wordLiteral,entry,Function.comp_def]
theorem actual_scalar_bargmann_packet{n:ℕ}(a:Fin n→Label K 0)(v:P n→ℂ):
 scalarBargmannRead K N (scalarFockPacket N a v)=literalPacket N (scalarFlavor∘a) v:=by
 unfold scalarFockPacket literalPacket
 rw [map_sum]
 simp only [map_smul,scalar_bargmann_trace,MvPolynomial.smul_eq_C_mul]
#print axioms scalar_bargmann_create
#print axioms scalar_bargmann_remove
#print axioms actual_scalar_bargmann_packet
end AdS5CFT4.Protected.MultiFlavorJM
