import AdS5CFT4.SUSY.SurfaceSUSYReal
/-! Exact physical Lorentzian half-BPS count of the punctured
Gukov–Witten scalar defect. Each actual Majorana-Weyl seed of
opposite chirality is cut to eight real components. The
combined P/S condition derived from the genuine classical
variation is parametrized by these sixteen independent real
data, not independent complex Euclidean supersymmetries. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def gwA:MWfixed→ₗ[ℝ]MWfixed where
 toFun v:=⟨gwH16 *ᵥ v.val,by change majorana16 (gwH16 *ᵥ v.val)=_;rw [H16_real,MWfixed_condition]⟩
 map_add':=by
  intro u v;apply Subtype.ext
  change gwH16 *ᵥ (u.val+v.val)=gwH16 *ᵥ u.val+gwH16 *ᵥ v.val
  exact Matrix.mulVec_add _ _ _
 map_smul':=by
  intro r v;apply Subtype.ext
  change gwH16 *ᵥ (r • v.val)=r • (gwH16 *ᵥ v.val)
  exact Matrix.mulVec_smul _ _ _
def gwS:MWfixed→ₗ[ℝ]MWfixed where
 toFun v:=⟨gwSwap16 *ᵥ v.val,by change majorana16 (gwSwap16 *ᵥ v.val)=_;rw [S16_real,MWfixed_condition]⟩
 map_add':=by
  intro u v;apply Subtype.ext
  change gwSwap16 *ᵥ (u.val+v.val)=gwSwap16 *ᵥ u.val+gwSwap16 *ᵥ v.val
  exact Matrix.mulVec_add _ _ _
 map_smul':=by
  intro r v;apply Subtype.ext
  change gwSwap16 *ᵥ (r • v.val)=r • (gwSwap16 *ᵥ v.val)
  exact Matrix.mulVec_smul _ _ _
lemma gwA2(v:MWfixed):gwA (gwA v)=v:=by apply Subtype.ext;exact H16_square _
lemma gwS2(v:MWfixed):gwS (gwS v)= -v:=by apply Subtype.ext;exact S16_square _
lemma gwAS(v:MWfixed):gwA (gwS v)= -gwS (gwA v):=by apply Subtype.ext;exact H16_S16 _

def GWminus:Submodule ℝ MWfixed where
 carrier:={v|gwA v= -v}
 zero_mem':=by change gwA (0:MWfixed)= -0;rw [map_zero,neg_zero]
 add_mem':=by intro u v hu hv;change gwA (u+v)=_;rw [map_add,hu,hv,neg_add]
 smul_mem':=by intro r v hv;change gwA (r • v)=_;rw [map_smul,hv,smul_neg]
lemma GWminus_cond(v:MWfixed):v∈GWminus↔gwH16 *ᵥ v.val= -v.val:=by
 change gwA v= -v ↔ _
 exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
lemma GWminus_A(v:GWminus):gwA v.val= -v.val:=v.property

def gwMinus(v:MWfixed):MWfixed:=(1/2:ℝ) • (v-gwA v)
def gwPlus(v:MWfixed):MWfixed:=(1/2:ℝ) • (v+gwA v)
lemma gw_pm(v:MWfixed):gwMinus v+gwPlus v=v:=by unfold gwMinus gwPlus;module
lemma gwMinus_eig(v:MWfixed):gwA (gwMinus v)= -gwMinus v:=by
 rw [gwMinus,map_smul,map_sub,gwA2];module
lemma gwPlus_eig(v:MWfixed):gwA (gwPlus v)=gwPlus v:=by
 rw [gwPlus,map_smul,map_add,gwA2,add_comm]
lemma gwMinus_fixed(v:GWminus):gwMinus v.val=v.val:=by rw [gwMinus,GWminus_A];module
lemma gwPlus_fixed(v:GWminus):gwPlus v.val=0:=by rw [gwPlus,GWminus_A,add_neg_cancel,smul_zero]
lemma gwMinus_Sfixed(v:GWminus):gwMinus (gwS v.val)=0:=by
 rw [gwMinus,gwAS,GWminus_A,map_neg,neg_neg,sub_self,smul_zero]
lemma gwPlus_Sfixed(v:GWminus):gwPlus (gwS v.val)=gwS v.val:=by
 rw [gwPlus,gwAS,GWminus_A,map_neg,neg_neg];module
lemma gwMinus_add(u v:MWfixed):gwMinus (u+v)=gwMinus u+gwMinus v:=by unfold gwMinus;rw [map_add];module
lemma gwPlus_add(u v:MWfixed):gwPlus (u+v)=gwPlus u+gwPlus v:=by unfold gwPlus;rw [map_add];module
lemma gwMinus_smul(r:ℝ)(v:MWfixed):gwMinus (r • v)=r • gwMinus v:=by unfold gwMinus;rw [map_smul];module
lemma gwPlus_smul(r:ℝ)(v:MWfixed):gwPlus (r • v)=r • gwPlus v:=by unfold gwPlus;rw [map_smul];module

def splitGW(v:MWfixed):GWminus×GWminus:=
 (⟨gwMinus v,gwMinus_eig v⟩,
  ⟨gwS (gwPlus v),by change gwA (gwS (gwPlus v))= -gwS (gwPlus v);rw [gwAS,gwPlus_eig]⟩)
def joinGW(p:GWminus×GWminus):MWfixed:=p.1.val-gwS p.2.val
def equivGW:MWfixed≃ₗ[ℝ](GWminus×GWminus) where
 toFun:=splitGW
 invFun:=joinGW
 left_inv:=by intro v;change gwMinus v-gwS (gwS (gwPlus v))=v;rw [gwS2,sub_neg_eq_add,gw_pm]
 right_inv:=by
  intro p;apply Prod.ext
  · apply Subtype.ext
    change gwMinus (p.1.val-gwS p.2.val)=p.1.val
    have E:gwMinus (p.1.val-gwS p.2.val)=gwMinus p.1.val-gwMinus (gwS p.2.val):=by
     unfold gwMinus;rw [map_sub];module
    rw [E,gwMinus_fixed,gwMinus_Sfixed,sub_zero]
  · apply Subtype.ext
    change gwS (gwPlus (p.1.val-gwS p.2.val))=p.2.val
    have E:gwPlus (p.1.val-gwS p.2.val)=gwPlus p.1.val-gwPlus (gwS p.2.val):=by
     unfold gwPlus;rw [map_sub];module
    rw [E,gwPlus_fixed,gwPlus_Sfixed,zero_sub,map_neg,gwS2,neg_neg]
 map_add':=by
  intro u v;apply Prod.ext
  · apply Subtype.ext;exact gwMinus_add u v
  · apply Subtype.ext
    change gwS (gwPlus (u+v))=gwS (gwPlus u)+gwS (gwPlus v)
    rw [gwPlus_add,map_add]
 map_smul':=by
  intro r v;apply Prod.ext
  · apply Subtype.ext;exact gwMinus_smul r v
  · apply Subtype.ext
    change gwS (gwPlus (r • v))=r • gwS (gwPlus v)
    rw [gwPlus_smul,map_smul]
theorem GW_real_dim:Module.finrank ℝ GWminus=8:=by
 letI : Module.Free ℝ GWminus:=Module.Free.of_divisionRing ℝ GWminus
 have H:=LinearEquiv.finrank_eq equivGW
 rw [MWfixed_real_dim,Module.finrank_prod] at H
 omega
theorem GW_total_dim:Module.finrank ℝ (GWminus×GWminus)=16:=by
 letI : Module.Free ℝ GWminus:=Module.Free.of_divisionRing ℝ GWminus
 rw [Module.finrank_prod,GW_real_dim]

lemma right_neg(v:V16):right (-v)= -right v:=by ext p;rcases p with p|p <;>simp [right]
lemma right_smul(c:ℂ)(v:V16):right (c • v)=c • right v:=by ext p;rcases p with p|p <;>simp [right]
lemma right_inject:Function.Injective right:=Latitude.right_inj
lemma Cneg_condition(v:V16):majoranaC (right v)=right v↔majorana16 v= -v:=by
 rw [majorana_right,←right_neg]
 constructor
 · intro h
   exact neg_eq_iff_eq_neg.mp (right_inject h)
 · intro h; rw [h,neg_neg]
lemma Cpos_condition(v:V16):majoranaC (left v)=left v↔majorana16 v=v:=by
 rw [majorana_left]
 exact ⟨fun h=>left_inj_real h,congrArg left⟩
lemma i_MW_opposite(w:MWfixed):majorana16 (Complex.I • w.val)= -(Complex.I • w.val):=by
 rw [majorana16_smul,MWfixed_condition,show star Complex.I= -Complex.I by simp,neg_smul]
lemma opposite_MW(v:V16)(h:majorana16 v= -v):majorana16 ((-Complex.I) • v)=(-Complex.I) • v:=by
 rw [majorana16_smul,h,show star (-Complex.I)=Complex.I by simp,smul_neg,neg_smul]

/-- Every actual positive/negative Majorana-Weyl seed of the
combined pointwise punctured Cartan defect variation is
parametrized by exactly two proven eight-real subspaces. -/
theorem physical_seeds(b:ℂ)(x y:ℝ)(hb:b≠0)(hz:zcoord x y≠0)(u v:V16):
 (majoranaC (left u)=left u ∧ majoranaC (right v)=right v ∧
  ∀t l:ℝ,pVariation b x y (left u)+sVariation b t l x y (right v)=0)
 ↔∃a p:GWminus,u=a.val.val ∧ v=Complex.I • p.val.val:=by
 constructor
 · rintro ⟨hU,hV,h⟩
   have Uc:majorana16 u=u:=(Cpos_condition u).mp hU
   have Vc:majorana16 v= -v:=(Cneg_condition v).mp hV
   obtain ⟨U,V⟩:gwH *ᵥ left u= -left u ∧ gwH *ᵥ right v= -right v:=
    (all_variations_iff b x y hb hz _ _).mp h
   rw [Hleft,←left_neg] at U
   rw [Hright,←right_neg] at V
   have Uh:=left_inj_real U
   have Vh:=right_inject V
   let a:MWfixed:=⟨u,Uc⟩
   let p:MWfixed:=⟨(-Complex.I) • v,opposite_MW v Vc⟩
   have Ph:p∈GWminus:=by
    rw [GWminus_cond]
    change gwH16 *ᵥ ((-Complex.I) • v)= -((-Complex.I) • v)
    rw [Matrix.mulVec_smul,Vh,smul_neg]
   refine ⟨⟨a,(GWminus_cond a).mpr Uh⟩,⟨p,Ph⟩,rfl,?_⟩
   change v=Complex.I • ((-Complex.I) • v)
   rw [smul_smul,show Complex.I * -Complex.I=1 by rw [mul_neg,Complex.I_mul_I,neg_neg],one_smul]
 · rintro ⟨a,p,rfl,rfl⟩
   refine ⟨(Cpos_condition _).mpr (MWfixed_condition a.val),(Cneg_condition _).mpr (i_MW_opposite p.val),?_⟩
   apply (all_variations_iff b x y hb hz _ _).mpr
   constructor
   · rw [Hleft,(GWminus_cond a.val).mp a.property,left_neg]
   · rw [Hright,Matrix.mulVec_smul,(GWminus_cond p.val).mp p.property,smul_neg,right_neg]
#print axioms GW_real_dim
#print axioms GW_total_dim
#print axioms physical_seeds
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
