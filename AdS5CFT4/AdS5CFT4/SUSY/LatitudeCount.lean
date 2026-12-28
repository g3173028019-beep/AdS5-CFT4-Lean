import AdS5CFT4.SUSY.LatitudeChiral
/-! Exact independent complexified supersymmetry dimension of the
genuine 4d Euclidean Wilson latitude variation. No inappropriate
Lorentzian Majorana reality condition on the Euclidean circle.
The Poincare seed eigenspace has dimension 8 and the conformal
seed is its uniquely determined chiral graph for cos θ≠0. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def pureH:V16→ₗ[ℂ]V16 where
 toFun v:=H16 *ᵥ v
 map_add':=Matrix.mulVec_add H16
 map_smul':=Matrix.mulVec_smul H16
def pureS:V16→ₗ[ℂ]V16 where
 toFun v:=S16lat *ᵥ v
 map_add':=Matrix.mulVec_add S16lat
 map_smul':=Matrix.mulVec_smul S16lat
lemma pureH2(v:V16):pureH (pureH v)=v:=H16_twice v
lemma pureS2(v:V16):pureS (pureS v)= -v:=S16_twice v
lemma pureHS(v:V16):pureH (pureS v)= -pureS (pureH v):=H16_S16 v

def LatHalf:Submodule ℂ V16 where
 carrier:={v|pureH v=v}
 zero_mem':=pureH.map_zero
 add_mem':=by intro u v hu hv;change pureH (u+v)=_;rw [map_add,hu,hv]
 smul_mem':=by intro r v hv;change pureH (r • v)=_;rw [map_smul,hv]
lemma LatHalf_cond(v:V16):v∈LatHalf↔H16 *ᵥ v=v:=by
 change pureH v=v ↔ H16 *ᵥ v=v
 rfl
lemma LatHalf_H(v:LatHalf):pureH v.val=v.val:=v.property
def lplus(v:V16):V16:=(1/2:ℂ) • (v+pureH v)
def lminus(v:V16):V16:=(1/2:ℂ) • (v-pureH v)
lemma lpm(v:V16):lplus v+lminus v=v:=by unfold lplus lminus;module
lemma lplus_H(v:V16):pureH (lplus v)=lplus v:=by rw [lplus,map_smul,map_add,pureH2,add_comm]
lemma lminus_H(v:V16):pureH (lminus v)= -lminus v:=by rw [lminus,map_smul,map_sub,pureH2];module
lemma lplus_fixed(v:LatHalf):lplus v.val=v.val:=by rw [lplus,LatHalf_H];module
lemma lminus_fixed(v:LatHalf):lminus v.val=0:=by rw [lminus,LatHalf_H,sub_self,smul_zero]
lemma lplus_Sfixed(v:LatHalf):lplus (pureS v.val)=0:=by rw [lplus,pureHS,LatHalf_H,add_neg_cancel,smul_zero]
lemma lminus_Sfixed(v:LatHalf):lminus (pureS v.val)=pureS v.val:=by rw [lminus,pureHS,LatHalf_H];module
lemma lplus_add(u v:V16):lplus (u+v)=lplus u+lplus v:=by unfold lplus;rw [map_add];module
lemma lminus_add(u v:V16):lminus (u+v)=lminus u+lminus v:=by unfold lminus;rw [map_add];module
lemma lplus_smul(r:ℂ)(v:V16):lplus (r • v)=r • lplus v:=by unfold lplus;rw [map_smul];module
lemma lminus_smul(r:ℂ)(v:V16):lminus (r • v)=r • lminus v:=by unfold lminus;rw [map_smul];module

def latSplit(v:V16):LatHalf×LatHalf:=
 (⟨lplus v,lplus_H v⟩,⟨pureS (lminus v),by
    change pureH (pureS (lminus v))=_
    rw [pureHS,lminus_H,map_neg,neg_neg]⟩)
def latJoin(p:LatHalf×LatHalf):V16:=p.1.val-pureS p.2.val
def latEquiv:V16≃ₗ[ℂ](LatHalf×LatHalf) where
 toFun:=latSplit
 invFun:=latJoin
 left_inv:=by
  intro v;change lplus v-pureS (pureS (lminus v))=v
  rw [pureS2,sub_neg_eq_add,lpm]
 right_inv:=by
  intro p;apply Prod.ext
  · apply Subtype.ext
    change lplus (p.1.val-pureS p.2.val)=p.1.val
    have F:lplus (p.1.val-pureS p.2.val)=lplus p.1.val-lplus (pureS p.2.val):=by
     unfold lplus;rw [map_sub];module
    rw [F,lplus_fixed,lplus_Sfixed,sub_zero]
  · apply Subtype.ext
    change pureS (lminus (p.1.val-pureS p.2.val))=p.2.val
    have F:lminus (p.1.val-pureS p.2.val)=lminus p.1.val-lminus (pureS p.2.val):=by
     unfold lminus;rw [map_sub];module
    rw [F,lminus_fixed,lminus_Sfixed,zero_sub,map_neg,pureS2,neg_neg]
 map_add':=by
  intro u v;apply Prod.ext
  · apply Subtype.ext;exact lplus_add u v
  · apply Subtype.ext;change pureS (lminus (u+v))=pureS (lminus u)+pureS (lminus v)
    rw [lminus_add,map_add]
 map_smul':=by
  intro r v;apply Prod.ext
  · apply Subtype.ext;exact lplus_smul r v
  · apply Subtype.ext;change pureS (lminus (r • v))=r • pureS (lminus v)
    rw [lminus_smul,map_smul]

lemma V16_complex_dim:Module.finrank ℂ V16=16:=by
 rw [Module.finrank_pi_fintype]
 norm_num [Fintype.card_prod,Fintype.card_sum]
theorem latitude_complex_dim:Module.finrank ℂ LatHalf=8:=by
 letI : Module.Free ℂ LatHalf:=Module.Free.of_divisionRing ℂ LatHalf
 have H:=LinearEquiv.finrank_eq latEquiv
 rw [V16_complex_dim,Module.finrank_prod] at H
 omega

theorem latitude_all_seeds(s c:ℝ)(hs:s^2+c^2=1)(hc:c≠0)(h:s≠0)(u v:V16):
 latCondition s c (left u) (right v)↔∃a:LatHalf,u=a.val ∧ v=G16 s c *ᵥ a.val:=by
 rw [chiral_latitude s c hs hc]
 constructor
 · rintro ⟨E,J⟩
   have F:=J.resolve_left h
   exact ⟨⟨u,(LatHalf_cond u).mpr F⟩,rfl,E⟩
 · rintro ⟨a,rfl,E⟩
   exact ⟨E,Or.inr (LatHalf_cond a.val |>.mp a.property)⟩

/-- At the genuinely constant scalar circle (sin θ=0), the extra
projection disappears. Every one of the sixteen independent
complex Poincare seeds determines a conformal seed. -/
theorem circle_enhanced(c:ℝ)(hc:c^2=1)(h:c≠0)(u v:V16):
 latCondition 0 c (left u) (right v)↔v=G16 0 c *ᵥ u:=by
 rw [chiral_latitude 0 c (by simpa using hc) h]
 simp
#print axioms latitude_complex_dim
#print axioms latitude_all_seeds
#print axioms circle_enhanced
end AdS5CFT4.SUSY.IIBSpin.Latitude
