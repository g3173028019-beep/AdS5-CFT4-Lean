import AdS5CFT4.Moduli.TenS5ChiralE6CosetJet
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def gaugeOf(i:Axis):Idx:=.inl (complementPair i)
def activeT(i:Axis):Idx:=.inr (i,if i<3 then 1 else 0)
def passiveT(i:Axis):Idx:=.inr (i,if i<3 then 0 else 1)
lemma cert_tensor_triplet:∀i:Axis,xPartner (gaugeOf i)=activeT i∧xPartner (activeT i)=gaugeOf i∧xPartner (passiveT i)=passiveT i∧xSign (gaugeOf i)≠0∧xSign (activeT i)≠0∧xSign (passiveT i)=0∧(xSign (activeT i))^2=1∧gaugeOf i≠activeT i∧activeT i≠passiveT i∧gaugeOf i≠passiveT i:=by decide
lemma cert_tensor_gauge:∀g:Pair15,mixed g=false→∃i:Axis,complementPair i=g:=by decide
lemma cert_tensor_partition:∀n:Idx,(∃i:Axis,n=gaugeOf i∨n=activeT i∨n=passiveT i)∨(∃g:Pair15,mixed g=true∧n=.inl g):=by decide
lemma cert_tensor_pair:∀i:Axis,mixed (complementPair i)=false∧xSign (activeT i)=xSign (gaugeOf i):=by decide
lemma actual_lower_diag(d:Vec)(χ:ℝ)(n:Idx):lower d χ n n=(Dweight d n)⁻¹*(1+(cosh χ-1)*supportReal n)*(Dweight d n)⁻¹:=by rw [actual_lower_entry,actual_boost_diag]
/-- True matrix entry vanishes away from the chiral partner, not a
truncation of the lower gauge/tensor kinetic matrix. -/
lemma actual_lower_off_support(d:Vec)(χ:ℝ)(n m:Idx)(hn:n≠m)(hm:m≠xPartner n):lower d χ n m=0:=by
 have H:n≠xPartner m:=by intro h;apply hm;have E:=congrArg xPartner h;rw [(cert_x_props m).1] at E;exact E.symm
 rw [actual_lower_entry,actual_boost_off χ n m hn];simp [X,mono,H]
lemma actual_lower_inactive(d:Vec)(χ:ℝ)(n m:Idx)(hn:n≠m)(h:xSign n=0):lower d χ n m=0:=by rw [actual_lower_entry,actual_boost_off χ n m hn,actual_Xrow_zero n m h];ring
/-- Each true inside gauge links to just one doublet component; its
symplectic companion is inactive. The nine mixed gauges have no
matter kinetic cross entry. All other slots physically absent. -/
theorem actual_gaugeTensor_isolation(d:Vec)(χ:ℝ)(i:Axis)(n:Idx)(ng:n≠gaugeOf i)(na:n≠activeT i)(np:n≠passiveT i):lower d χ (gaugeOf i) n=0∧lower d χ (activeT i) n=0∧lower d χ (passiveT i) n=0:=by
 obtain ⟨G,A,P,rest⟩:=cert_tensor_triplet i
 refine ⟨actual_lower_off_support d χ _ _ ng.symm (by rwa [G]),actual_lower_off_support d χ _ _ na.symm (by rwa [A]),actual_lower_off_support d χ _ _ np.symm (by rwa [P])⟩
theorem actual_mixed_gauge_isolation(d:Vec)(χ:ℝ)(g:Pair15)(hm:mixed g=true)(n:Idx)(hn:n≠.inl g):lower d χ (.inl g) n=0:=by
 have H:supportReal (.inl g)=0:=by rw [actual_gauge_support,hm];rfl
 exact actual_lower_inactive d χ _ _ hn.symm (actual_support_zero_imp _ H)
/-- Literal nonzero block parameters read from inverse coset. -/
def pairD(d:Vec)(i:Axis):ℝ:=d (aOf (complementPair i))*d (bOf (complementPair i))
def sigT(i:Axis):ℝ:=(xSign (activeT i):ℝ)
def fG(d:Vec)(χ:ℝ)(i:Axis):ℝ:=cosh χ/(pairD d i)^2
def fU(d:Vec)(χ:ℝ)(i:Axis):ℝ:=(d i)^2*cosh χ
def fV(d:Vec)(i:Axis):ℝ:=(d i)^2
def cGU(d:Vec)(χ:ℝ)(i:Axis):ℝ:=sigT i*d i/pairD d i*sinh χ
lemma actual_triplet_D(d:Vec)(tp:∀i,0<d i)(i:Axis):Dweight d (gaugeOf i)=pairD d i∧Dweight d (activeT i)=(d i)⁻¹∧Dweight d (passiveT i)=(d i)⁻¹:=by
 unfold gaugeOf activeT passiveT pairD;rw [actual_Dwedge d tp,actual_Dvec d tp,actual_Dvec d tp];simp
/-- Actual physical lower 3×3 block entries, including opposite
sign links and anisotropic original SL6 weights. -/
theorem actual_gaugeTensor_entries(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis):lower d χ (gaugeOf i) (gaugeOf i)=fG d χ i∧lower d χ (activeT i) (activeT i)=fU d χ i∧lower d χ (passiveT i) (passiveT i)=fV d i∧lower d χ (gaugeOf i) (activeT i)=cGU d χ i:=by
 obtain ⟨G,A,P,hg,ha,hp,hs,hga,hap,hgp⟩:=cert_tensor_triplet i
 obtain ⟨DG,DU,DV⟩:=actual_triplet_D d tp i
 have Dp:0<pairD d i:=mul_pos (tp _) (tp _)
 refine ⟨?_,?_,?_,?_⟩
 · rw [actual_lower_diag,DG,actual_support_one _ hg];unfold fG;field_simp [Dp.ne'];ring
 · rw [actual_lower_diag,DU,actual_support_one _ ha,inv_inv];unfold fU;ring
 · rw [actual_lower_diag,DV,actual_support_zero _ hp,inv_inv];unfold fV;ring
 · rw [actual_lower_entry,DG,DU,inv_inv,actual_boost_off χ _ _ hga]
   have E:X (gaugeOf i) (activeT i)=sigT i:=by unfold X mono sigT;rw [A,if_pos rfl]
   rw [E];unfold cGU;ring
#print axioms cert_tensor_triplet
#print axioms cert_tensor_partition
#print axioms actual_gaugeTensor_isolation
#print axioms actual_mixed_gauge_isolation
#print axioms actual_gaugeTensor_entries
end AdS5CFT4.Moduli.ChiralE6
