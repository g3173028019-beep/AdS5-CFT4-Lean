import AdS5CFT4.SUSY.FermionDilatationDictionary
/-! Actual finite-color selected tree supercharge partner of the
single-fermion tower. The scalar degree-one sector is literally
its polynomial coefficient packet indexed by the adjoint matrix
entry, not a spin-chain distinguishable-site state. S maps each
fermionic entry to its scalar counterpart; Q reverses it.
The dynamical source Ward [D₂,J₀]=0 (Beisert 0307015 Eq2.10)
will be used explicitly for the partner eigenvalue, without
pretending to have checked the full mixed-sector interaction. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace Protected.Gaugino
abbrev OneScalar(N:ℕ):=Color N→Fock N
def toScalar(N:ℕ):Fock N→ₗ[ℂ]OneScalar N where
 toFun w p:=A p w
 map_add' u v:=by funext p;exact map_add _ _ _
 map_smul' r v:=by funext p;exact map_smul _ _ _
def toFerm(N:ℕ):OneScalar N→ₗ[ℂ]Fock N where
 toFun v:=∑a:Fin N,∑b:Fin N,C (a,b) (v (a,b))
 map_add' u v:=by simp [Finset.sum_add_distrib]
 map_smul' r v:=by simp [Finset.smul_sum,map_smul]
theorem exact_QS(N:ℕ)(w:Fock N):toFerm N (toScalar N w)=count N w:=by
 simp [toFerm,toScalar,count,E,LinearMap.sum_apply]
theorem partner_nonzero{N L:ℕ}(w:Fock N)(hL:L≠0)(hw:w≠0)(hn:count N w=(L:ℂ) • w):
 toScalar N w≠0:=by
 intro h
 have E:=exact_QS N w
 rw [h,map_zero,hn] at E
 exact smul_ne_zero (by exact_mod_cast hL) hw E.symm

lemma ann_anti{N:ℕ}(p q:Color N):A p*A q= -(A q*A p):=by
 ext w
 simp only [Module.End.mul_apply,LinearMap.neg_apply]
 exact CliffordAlgebra.contractLeft_comm _ _ _
lemma ann_bilinear{N:ℕ}(p q r:Color N):
 E p q*A r-A r*E p q= -(δ r p • A q):=by
 unfold E
 calc
  _=C p*(A q*A r)-(A r*C p)*A q:=by simp only [mul_assoc]
  _=C p*(-(A r*A q))-(δ r p • 1-C p*A r)*A q:=by rw [ann_anti q r,car_move]
  _=_:=by
   ext v
   simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_neg]
   abel
lemma gauge_ann{N:ℕ}(i j a b:Fin N):
 gauge i j*A (a,b)-A (a,b)*gauge i j=
 -(if i=a then A (j,b) else 0)+(if j=b then A (a,i) else 0):=by
 unfold gauge
 simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
 have E1(k:Fin N):
  (E (i,k) (j,k)-E (k,j) (k,i))*A (a,b)-A (a,b)*(E (i,k) (j,k)-E (k,j) (k,i))=
   -(δ (a,b) (i,k) • A (j,k))+δ (a,b) (k,j) • A (k,i):=by
  calc
   _=(E (i,k) (j,k)*A (a,b)-A (a,b)*E (i,k) (j,k))-
      (E (k,j) (k,i)*A (a,b)-A (a,b)*E (k,j) (k,i)):=by rw [sub_mul,mul_sub];abel
   _=_:=by rw [ann_bilinear,ann_bilinear,sub_neg_eq_add]
 simp_rw [E1,Finset.sum_add_distrib,Finset.sum_neg_distrib]
 by_cases h:i=a <;>by_cases k:j=b <;>simp [δ,Prod.mk.injEq,ite_smul,h,k,eq_comm,Finset.sum_ite_eq,Finset.sum_ite_eq']
def scalarGauge{N:ℕ}(i j:Fin N)(v:OneScalar N)(a b:Fin N):Fock N:=
 gauge i j (v (a,b))+(if i=a then v (j,b) else 0)-(if j=b then v (a,i) else 0)
theorem partner_gauge{N:ℕ}(w:Fock N)(hg:∀i j:Fin N,gauge i j w=0)(i j a b:Fin N):
 scalarGauge i j (toScalar N w) a b=0:=by
 have E:=congrArg (fun D:Op N=>D w) (gauge_ann i j a b)
 simp only [LinearMap.sub_apply,Module.End.mul_apply,hg,map_zero,sub_zero,LinearMap.add_apply,LinearMap.neg_apply] at E
 unfold scalarGauge toScalar
 simp only [LinearMap.coe_mk,AddHom.coe_mk]
 by_cases h:i=a <;>by_cases k:j=b <;>
  simp [h,k] at E ⊢ <;>rw [E] <;>abel
theorem partner_scalar_center{N:ℕ}(w:Fock N)(hc:centerRemove N w=0):
 (∑i:Fin N,toScalar N w (i,i))=0:=by
 simpa [toScalar,centerRemove,LinearMap.sum_apply] using hc
lemma center_anti{N:ℕ}(p:Color N):centerRemove N*A p= -(A p*centerRemove N):=by
 unfold centerRemove
 simp only [Finset.sum_mul,Finset.mul_sum,ann_anti _ p,Finset.sum_neg_distrib]
theorem partner_fermion_center{N:ℕ}(w:Fock N)(hc:centerRemove N w=0)(p:Color N):
 centerRemove N (toScalar N w p)=0:=by
 have E:=congrArg (fun D:Op N=>D w) (center_anti p)
 simpa [toScalar,hc,Module.End.mul_apply,LinearMap.neg_apply] using E
/-- Given the source one-loop Ward identity on the selected
physical subsector (not a new proof of the full mixed D2), the
actual nonzero descendant shares its parent's anomalous weight. -/
theorem source_ward_partner{N:ℕ}(M:Module.End ℂ (OneScalar N))
 (ward:∀w:Fock N,M (toScalar N w)=toScalar N (H N w))
 (w:Fock N)(e:ℂ)(he:H N w=e • w):
 M (toScalar N w)=e • toScalar N w:=by rw [ward,he,map_smul]
#print axioms exact_QS
#print axioms partner_nonzero
#print axioms partner_gauge
#print axioms partner_fermion_center
#print axioms source_ward_partner
end AdS5CFT4.SUSY.FermionD2
