import AdS5CFT4.Localization.InstantonRectangleLocalPole
/-! # All-color rectangular residue algebra
The *ordered* p×q component uses half of the off-diagonal transpose
orbit weight in Chester–Green–Pufu–Wang–Wen (1912.13365), Eq.3.48.
At p=q there is only one ordered component. The regulated rectangle
selection theorem (Appendix B) and Eq.3.48 for 1×k (Appendix C) are
published physical inputs; the mixed general orbit evaluation is a
separate input. Here the actual finite grid product is reduced by
the previously verified telescoping identity for every color.
-/
noncomputable section
open Finset Complex
namespace AdS5CFT4.Localization.RectangleRank
open InstantonRectangle

def shifted{N:ℕ}(a:Fin N→ℝ)(i j:Fin N)(v:ℂ):ℂ:=v+((a i-a j:ℝ):ℂ)
def edgeProd{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(S:Finset (Fin N))(v:ℂ):ℂ:=
  ∏j∈S,edge p q (shifted a i j v)
def correctionSum{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(S:Finset (Fin N))(v:ℂ):ℂ:=
  ∑j∈S,simple p q (shifted a i j v)*edgeProd p q a i (S.erase j) v

def grid{N:ℕ}(p q:ℕ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):ℂ:=
  (∏j:Fin N,rectangle (shifted a i j v) p q)*
    (coeff p q+Complex.I*corr p q*(∑j:Fin N,1/correctionDen p q (shifted a i j v)))

def reduced{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):ℂ:=
  coeff p q*edgeProd p q a i univ v+Complex.I*corr p q*correctionSum p q a i univ v

theorem actual_color_grid{N:ℕ}(p q:ℕ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ)
    (Z:∀j:Fin N,∀k:ℤ,shift (shifted a i j v) k≠0):
    grid p q a i v=reduced p q a i v:=by
  unfold grid reduced edgeProd correctionSum
  simp_rw [actual_rectangle _ (Z _),edge_factor]
  rw [mul_add,mul_comm _ (coeff _ _)]
  congr 1
  rw [mul_left_comm,←mul_assoc,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←prod_erase_mul _ _ (mem_univ j)]
  calc
    _=(edge p q (shifted a i j v)*(1/correctionDen p q (shifted a i j v)))*
      ∏l∈univ.erase j,edge p q (shifted a i l v):=by ring
    _=_:=by rw [correction_contract p q _ (Z j)];rfl

/-- Split the literal finite marked-color insertion into self and all
other colors; there is no assumption of independence of eigenvalues. -/
theorem correction_split{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):
    correctionSum p q a i univ v=
      simple p q v*edgeProd p q a i (univ.erase i) v+
      edge p q v*correctionSum p q a i (univ.erase i) v:=by
  unfold correctionSum
  rw [←sum_erase_add univ _ (mem_univ i),add_comm,mul_sum]
  have I:shifted a i i v=v:=by simp [shifted]
  rw [I]
  apply congrArg (fun z:ℂ↦simple p q v*edgeProd p q a i (univ.erase i) v+z)
  apply sum_congr rfl
  intro j J
  have A:j≠i:=(mem_erase.mp J).1
  have E:edgeProd p q a i (univ.erase j) v=
      edge p q v*edgeProd p q a i ((univ.erase i).erase j) v:=by
    unfold edgeProd
    have F:((univ:Finset (Fin N)).erase j).erase i=(univ.erase i).erase j:=by
      ext l; simp [and_comm]
    rw [←prod_erase_mul _ _ (mem_erase.mpr ⟨A.symm,mem_univ i⟩),F,I]
    ring
  rw [E]
  ring

theorem edge_split{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):
    edgeProd p q a i univ v=edge p q v*edgeProd p q a i (univ.erase i) v:=by
  unfold edgeProd
  rw [←prod_erase_mul _ _ (mem_univ i)]
  simp [shifted,mul_comm]

def removedRank{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):ℂ:=
  coeff p q*removed p q v*edgeProd p q a i (univ.erase i) v+
  Complex.I*corr p q*(simpleRemoved p q v*edgeProd p q a i (univ.erase i) v+
    removed p q v*correctionSum p q a i (univ.erase i) v)

theorem actual_rank_cancel{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ)(V:v≠Complex.I):
    (v-Complex.I)*reduced p q a i v=removedRank p q a i v:=by
  unfold reduced removedRank
  rw [edge_split,correction_split]
  calc
    _=coeff p q*((v-Complex.I)*edge p q v)*edgeProd p q a i (univ.erase i) v+
      Complex.I*corr p q*(((v-Complex.I)*simple p q v)*edgeProd p q a i (univ.erase i) v+
        ((v-Complex.I)*edge p q v)*correctionSum p q a i (univ.erase i) v):=by ring
    _=_:=by rw [edge_cancel _ _ _ V,simple_cancel _ _ _ V]

def residueRank{N:ℕ}(p q:ℂ)(a:Fin N→ℝ)(i:Fin N):ℂ:=Complex.I*removedRank p q a i Complex.I

theorem actual_readout{N:ℕ}(p q:ℂ)(P:p≠0)(Q:q≠0)(S:p+q≠0)(a:Fin N→ℝ)(i:Fin N):
    residueRank p q a i=-(p+q)/(p*q)*edgeProd p q a i (univ.erase i) Complex.I-
      Complex.I*(p-q)^2*correctionSum p q a i (univ.erase i) Complex.I:=by
  unfold residueRank removedRank
  rw [removed_I p q S,simpleRemoved_I p q S]
  unfold coeff corr
  field_simp [P,Q,S]
  ring_nf
  have K:Complex.I^3= -Complex.I:=by rw [pow_succ,Complex.I_sq];ring
  have L:Complex.I^4=1:=by rw [show Complex.I^4=(Complex.I^2)^2 by ring,Complex.I_sq];norm_num
  simp only [Complex.I_sq,K,L]
  ring

#print axioms actual_rank_cancel
#print axioms actual_readout
end AdS5CFT4.Localization.RectangleRank
