import AdS5CFT4.SUSY.SurfaceSuperPhysical
import AdS5CFT4.SUSY.SurfaceSuperClosure
import AdS5CFT4.SUSY.SurfaceD3Sheet
/-! The selected real matrix algebra odd space is *exactly* the
regular surface D3 whole-sheet κ-preserved seed space in a physical
Clifford-to-twistor frame. Independently, the punctured classical
SYM variation gives the same real P/S seed family. This does not
assert existence or identification of the interacting defect SCFT,
nor global group covers or finite-N defect operator equivalence. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.Surface
open IIBSpin IIBSpin.SurfaceSUSY

theorem sheet_neutral(u φ0:ℝ)(B:SpinFlavor):
 surfacePreserved u φ0 (physicalSeed B)↔chargedOdd B:=by
 rw [actual_surface_iff,physical_gate_iff]
theorem sheet_exact_odd(u φ0:ℝ)(f:V16):
 surfacePreserved u φ0 f↔∃ B:SurfaceOdd,physicalSeed B.val=f:=by
 constructor
 · intro H
   rcases physicalSeed_surj f with ⟨B,rfl⟩
   exact ⟨⟨B,(sheet_neutral u φ0 B).mp H⟩,rfl⟩
 · rintro ⟨B,rfl⟩
   exact (sheet_neutral u φ0 B.val).mpr B.2

theorem SYM_family_matrix(b:ℂ)(x y:ℝ)(hb:b≠0)(hz:zcoord x y≠0)(u v:V16)
 (hU:majoranaC (left u)=left u)(hV:majoranaC (right v)=right v) :
 (∀t l:ℝ,pVariation b x y (left u)+sVariation b t l x y (right v)=0)↔
 ∃B:SurfaceOdd,physicalSeed B.val=u+v:=by
 constructor
 · intro h
   have E:∃a p:GWminus,u=a.val.val ∧ v=Complex.I • p.val.val:=
    (physical_seeds b x y hb hz u v).mp ⟨hU,hV,h⟩
   rcases E with ⟨a,p,rfl,rfl⟩
   apply (sheet_exact_odd 0 0 _).mp
   exact (surface_seed_real 0 0 _).mpr ⟨a,p,rfl⟩
 · rintro ⟨B,hB⟩
   have E:gwH16 *ᵥ (u+v)= -(u+v):=by
    rw [←hB];exact (physical_gate_iff B.val).mpr B.2
   have Uc:= (Cpos_condition u).mp hU
   have Vc:= (Cneg_condition v).mp hV
   have HC:majorana16 (u+v)=u-v:=by
    rw [show majorana16 (u+v)=majorana16 u+majorana16 v from MWconj.map_add u v,Uc,Vc,sub_eq_add_neg]
   have Hneg:majorana16 (-(u+v))= -(u-v):=by
    rw [show majorana16 (-(u+v))= -(majorana16 (u+v)) from MWconj.map_neg _,HC]
   have EC:=congrArg majorana16 E
   rw [H16_real,HC,Hneg] at EC
   rw [Matrix.mulVec_add] at E
   rw [Matrix.mulVec_sub] at EC
   have U:gwH16 *ᵥ u= -u:=by
    have Q:(2:ℝ) • (gwH16 *ᵥ u+u)=0:=by
     calc
      _=(gwH16 *ᵥ u+gwH16 *ᵥ v+(u+v))+
        (gwH16 *ᵥ u-gwH16 *ᵥ v+(u-v)):=by module
      _=0:=by rw [E,EC];abel
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp Q).resolve_left (by norm_num))
   have V:gwH16 *ᵥ v= -v:=by
    exact eq_neg_of_add_eq_zero_left (by
      calc
       gwH16 *ᵥ v+v=(gwH16 *ᵥ u+gwH16 *ᵥ v+(u+v))-(gwH16 *ᵥ u+u):=by abel
       _=0:=by rw [E,U];abel)
   apply (all_variations_iff b x y hb hz _ _).mpr
   rw [Hleft,Hright,U,V,left_neg,right_neg]
   exact ⟨rfl,rfl⟩
#print axioms sheet_neutral
#print axioms sheet_exact_odd
#print axioms SYM_family_matrix
end AdS5CFT4.SUSY.Super.Surface
