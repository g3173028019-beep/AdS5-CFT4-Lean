import AdS5CFT4.SUSY.FermionDilatationPartner
/-! Genuine mixed scalar/fermion color word partner of the
finite-rank cubic. Exact coefficient of Z_ab in S Tr Ψ³ is
3(Ψ²)_ba, not an independent large-N spin site. The physical
mixed one-loop Ward is an explicitly supplied source input. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace Protected.Gaugino
lemma triple_contraction{N:ℕ}(a p q r:Color N):
 A a (triple p q r)=δ a p • (gen q*gen r)-δ a q • (gen p*gen r)+δ a r • (gen p*gen q):=by
 have H:=remove_triple (colorMode a) (colorMode p) (colorMode q) (colorMode r)
 simpa [A,triple,pair,create,gen,modeKr,mode_eq,δ,kr] using H
lemma cubic_front{N:ℕ}(a b:Fin N):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,δ (a,b) (i,j) • (gen (j,k)*gen (k,i)))=
 ∑k:Fin N,gen (b,k)*gen (k,a):=by
 simp [δ,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_ite_irrel]
lemma cubic_middle{N:ℕ}(a b:Fin N):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,δ (a,b) (j,k) • (gen (i,j)*gen (k,i)))=
 -(∑k:Fin N,gen (b,k)*gen (k,a)):=by
 have H:(∑i:Fin N,∑j:Fin N,∑k:Fin N,δ (a,b) (j,k) • (gen (i,j)*gen (k,i)))=
   ∑i:Fin N,gen (i,a)*gen (b,i):=by simp [δ,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
 rw [H]
 have E(i:Fin N):gen (i,a)*gen (b,i)= -(gen (b,i)*gen (i,a)):=actual_anticommutation _ _
 simp only [E,Finset.sum_neg_distrib]
lemma cubic_back{N:ℕ}(a b:Fin N):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,δ (a,b) (k,i) • (gen (i,j)*gen (j,k)))=
 ∑k:Fin N,gen (b,k)*gen (k,a):=by
 simp [δ,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_ite_irrel]
theorem actual_mixed_cubic{N:ℕ}(a b:Fin N):
 toScalar N (traceWord N 3) (a,b)=(3:ℂ) • ((mat N)^2) b a:=by
 change A (a,b) (traceWord N 3)=_
 rw [true_trace_cube]
 simp only [map_sum,triple_contraction,Finset.sum_add_distrib,Finset.sum_sub_distrib,cubic_front,cubic_middle,cubic_back,
  pow_two,Matrix.mul_apply,mat]
 module
theorem actual_cubic_partner_nonzero{N:ℕ}(hN:1<N):toScalar N (traceWord N 3)≠0:=
 partner_nonzero _ (by decide : (3:ℕ)≠0) (cubic_nonzero hN) (trace_count N 3)
theorem actual_cubic_partner_gauge{N:ℕ}(i j a b:Fin N):
 scalarGauge i j (toScalar N (traceWord N 3)) a b=0:=
 partner_gauge _ (trace_gauge N 3) i j a b
theorem actual_cubic_partner_centers(N:ℕ):
 (∑i:Fin N,toScalar N (traceWord N 3) (i,i))=0 ∧
 (∀p:Color N,centerRemove N (toScalar N (traceWord N 3) p)=0):=by
 have H:centerRemove N (traceWord N 3)=0:=by simpa using trace_center N 0
 exact ⟨partner_scalar_center _ H,partner_fermion_center _ H⟩
theorem physical_partner_spectrum{N:ℕ}(hN:0<N)(M:Module.End ℂ (OneScalar N))
 (ward:∀w:Fock N,M (toScalar N w)=toScalar N (H N w)):
 M (toScalar N (traceWord N 3))=(6:ℂ) • toScalar N (traceWord N 3):=
 source_ward_partner M ward _ _ (cubic_spectrum hN)
#print axioms actual_mixed_cubic
#print axioms actual_cubic_partner_nonzero
#print axioms actual_cubic_partner_gauge
#print axioms actual_cubic_partner_centers
#print axioms physical_partner_spectrum
end AdS5CFT4.SUSY.FermionD2
