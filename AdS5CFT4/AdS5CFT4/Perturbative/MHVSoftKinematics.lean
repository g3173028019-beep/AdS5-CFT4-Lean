import AdS5CFT4.Perturbative.BCFWMHVAdjacent

/-! Holomorphic soft insertion of one adjacent leg
between the last and zero hard legs of a cyclic
color-ordered amplitude. Its undotted spinor is
ε λ_s. Schouten/2×2 Cramer's rule fixes the precise
recoil of the two neighboring dotted spinors. The
same coefficients transport the actual single exterior
Grassmann algebra. This differs from a BCFW shear:
both momentum-receiving hard legs are retained. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVSoft
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
variable {n:ℕ}

def coeffL (l r s:Weyl):ℂ:=angle s r/angle l r
def coeffR (l r s:Weyl):ℂ:=angle l s/angle l r

theorem cramer_soft (l r s:Weyl)(H:angle l r≠0)(α:Fin 2):
    s α=coeffL l r s*l α+coeffR l r s*r α:=by
  unfold coeffL coeffR
  field_simp [H]
  fin_cases α <;>simp [angle] <;>ring

def appendLeg (u:Fin n→Weyl)(s:Weyl):Fin (n+1)→Weyl:=
  Fin.lastCases s u
def softSpinor (ε:ℂ)(s:Weyl):Weyl:=fun α=>ε*s α
def softU (u:Fin n→Weyl)(s:Weyl)(ε:ℂ):Fin (n+1)→Weyl:=
  appendLeg u (softSpinor ε s)

theorem append_hard (u:Fin n→Weyl)(s:Weyl)(i:Fin n):
    appendLeg u s i.castSucc=u i:=by simp [appendLeg]
theorem append_soft (u:Fin n→Weyl)(s:Weyl):
    appendLeg u s (Fin.last n)=s:=by simp [appendLeg]
theorem softU_hard (u:Fin n→Weyl)(s:Weyl)(ε:ℂ)(i:Fin n):
    softU u s ε i.castSucc=u i:=append_hard _ _ _
theorem softU_last (u:Fin n→Weyl)(s:Weyl)(ε:ℂ):
    softU u s ε (Fin.last n)=softSpinor ε s:=append_soft _ _

def recoilV(u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)(ε:ℂ):Fin n→Weyl:=
  fun i α=>v i α+(if i=l then ε*coeffL (u l) (u r) s*t α else 0)+
      (if i=r then ε*coeffR (u l) (u r) s*t α else 0)

theorem actual_recoil_totalP (u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)
    (H:angle (u l) (u r)≠0)(ε:ℂ)(α d:Fin 2):
    Ward.totalP u (recoilV u v s t l r ε) α d=
      Ward.totalP (softU u s ε) (appendLeg v t) α d:=by
  unfold Ward.totalP
  rw [Fin.sum_univ_castSucc]
  simp only [softU_hard,softU_last,append_hard,append_soft]
  unfold recoilV momentum softSpinor
  simp_rw [mul_add,mul_ite,mul_zero,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,if_true]
  rw [cramer_soft (u l) (u r) s H α]
  ring

theorem actual_recoil_Ward (u v:Fin n→Weyl)(s t:Weyl)(l r:Fin n)
    (H:angle (u l) (u r)≠0)(ε:ℂ)
    (P:∀ α d,Ward.totalP (softU u s ε) (appendLeg v t) α d=0)
    (α d:Fin 2)(a b:Fin 4)(C:ℂ):
    Ward.totalQ u α a (C•Ward.delta8 u)=0 ∧
      Ward.totalQbar (recoilV u v s t l r ε) d b (C•Ward.delta8 u)=0:=
  Ward.dressed_ward _ _ (fun α d=>(actual_recoil_totalP u v s t l r H ε α d).trans (P α d)) C α d a b

/-- The hard η_l,η_r generator shifts in the original
single exterior algebra: append ε(c_Lη_l+c_Rη_r) in
dual-coefficient coordinates, matching the same true
supermomentum decomposition. -/
def liftEta (u:Fin n→Weyl)(s:Weyl)(l r:Fin n)(ε:ℂ):
    Ward.LegVector n→ₗ[ℂ]Ward.LegVector (n+1) where
  toFun w:=fun p=>Fin.lastCases
    (ε*(coeffL (u l) (u r) s*w (l,p.2)+coeffR (u l) (u r) s*w (r,p.2)))
    (fun i=>w (i,p.2)) p.1
  map_add' v w:=by
    funext p
    rcases p with ⟨i,a⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [Fin.lastCases_last];ring
    · simp [Fin.lastCases_castSucc]
  map_smul' c w:=by
    funext p
    rcases p with ⟨i,a⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [Fin.lastCases_last];ring
    · simp [Fin.lastCases_castSucc]

theorem soft_supermomentum (u:Fin n→Weyl)(s:Weyl)(l r:Fin n)
    (H:angle (u l) (u r)≠0)(ε:ℂ)(α:Fin 2)(a:Fin 4):
    liftEta u s l r ε (Ward.qVector u α a)=Ward.qVector (softU u s ε) α a:=by
  funext p
  rcases p with ⟨i,b⟩
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [liftEta,LinearMap.coe_mk,AddHom.coe_mk,Fin.lastCases_last,Ward.qVector,
      softU_last,softSpinor]
    by_cases W:b=a
    · simp only [W,if_true]
      rw [←cramer_soft (u l) (u r) s H α]
    · simp [W]
  · simp [liftEta,Ward.qVector,softU_hard]

theorem actual_soft_delta8 (u:Fin n→Weyl)(s:Weyl)(l r:Fin n)
    (H:angle (u l) (u r)≠0)(ε:ℂ):
    ExteriorAlgebra.map (liftEta u s l r ε) (Ward.delta8 u)=Ward.delta8 (softU u s ε):=by
  unfold Ward.delta8
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext k
  exact soft_supermomentum u s l r H ε _ _

#print axioms actual_recoil_totalP
#print axioms actual_soft_delta8
end AdS5CFT4.Perturbative.MHVSoft
