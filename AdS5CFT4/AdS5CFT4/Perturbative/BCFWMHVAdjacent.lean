import AdS5CFT4.Perturbative.BCFWChannelPole
/-! # Actual MHV Parke–Taylor shift for an arbitrary adjacent pair.
For every length m+3 the cyclic ordering uses the actual Fin-indexed
spinor list. Shift u₀ using u_last. The incoming bracket stays fixed,
the outgoing bracket alone is affine. The supershift leaves the
actual exterior numerator fixed, so on regular points the whole MHV
expression has precisely the stated single-pole denominator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Topology
def orig (m:ℕ) (u:Fin (m+3)→Weyl):ℕ→Weyl:=extend (by omega) u
def adj (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):ℕ→Weyl:=
  extend (by omega) (shiftU u 0 (Fin.last (m+2)) z)
theorem adj_zero (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):
    adj m u z 0=fun α=>u 0 α+z*u (Fin.last (m+2)) α:=by
  funext α
  simp [adj,extend,shiftU]
theorem orig_zero (m:ℕ) (u:Fin (m+3)→Weyl):orig m u 0=u 0:=by simp [orig,extend]
theorem orig_one (m:ℕ) (u:Fin (m+3)→Weyl):orig m u 1=u 1:=by
  have H:1<m+3:=by omega
  simp [orig,extend,H]
theorem orig_last (m:ℕ) (u:Fin (m+3)→Weyl):orig m u (m+2)=u (Fin.last (m+2)):=by
  unfold orig
  exact extend_read (by omega) u (Fin.last (m+2))
theorem adj_mid (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ) (k:ℕ) (K:0<k) (B:k<m+3):
    adj m u z k=orig m u k:=by
  have F:(⟨k,B⟩:Fin (m+3))≠0:=fun H=>K.ne' (congrArg Fin.val H)
  funext α
  simp [adj,orig,extend,B,shiftU,F]
theorem adj_end (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):
    adj m u z (m+3)=adj m u z 0:=by unfold adj;exact extend_close _ _
theorem orig_end (m:ℕ) (u:Fin (m+3)→Weyl):orig m u (m+3)=orig m u 0:=by unfold orig;exact extend_close _ _
def edgeA (m:ℕ) (u:Fin (m+3)→Weyl):ℂ:=angle (u 0) (u 1)
def edgeB (m:ℕ) (u:Fin (m+3)→Weyl):ℂ:=angle (u (Fin.last (m+2))) (u 1)
theorem actual_outgoing (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):
    angle (adj m u z 0) (adj m u z 1)=edgeA m u+z*edgeB m u:=by
  rw [adj_zero,adj_mid m u z 1 (by omega) (by omega),orig_one]
  unfold edgeA edgeB angle
  ring
theorem actual_other (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ) (k:ℕ) (K:0<k) (B:k<m+3):
    angle (adj m u z k) (adj m u z (k+1))=angle (orig m u k) (orig m u (k+1)):=by
  rw [adj_mid m u z k K B]
  by_cases C:k+1<m+3
  · rw [adj_mid m u z (k+1) (by omega) C]
  · have E:k=m+2:=by omega
    subst k
    rw [show m+2+1=m+3 by omega,adj_end,orig_end,adj_zero,orig_zero,orig_last]
    unfold angle
    ring
def untouched (m:ℕ) (u:Fin (m+3)→Weyl):ℂ:=
  ∏ k∈(range (m+3)).erase 0,angle (orig m u k) (orig m u (k+1))
def shiftedDenom (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):ℂ:=
  ∏ k∈range (m+3),angle (adj m u z k) (adj m u z (k+1))
theorem actual_shiftedDenom (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):
    shiftedDenom m u z=(edgeA m u+z*edgeB m u)*untouched m u:=by
  unfold shiftedDenom untouched
  rw [←mul_prod_erase _ _ (mem_range.mpr (show 0<m+3 by omega)),actual_outgoing]
  congr 1
  apply prod_congr rfl
  intro k K
  exact actual_other m u z k (Nat.pos_of_ne_zero (mem_erase.mp K).1) (mem_range.mp (mem_erase.mp K).2)
def shiftedPT (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):ℂ:=(shiftedDenom m u z)⁻¹
theorem actual_PT_polygon (m:ℕ) (u v:Fin (m+3)→Weyl) (z:ℂ) (base:Mat)
    (P:∀α d,Ward.totalP (shiftU u 0 (Fin.last (m+2)) z) v α d=0):
    PT (fromWard (by omega) (shiftU u 0 (Fin.last (m+2)) z) v base P)=shiftedPT m u z:=rfl
def actualMHV (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):Ward.SuperPoly (m+3):=
  shiftedPT m u z•Ward.delta8 (shiftU u 0 (Fin.last (m+2)) z)
theorem actual_MHV_shift (m:ℕ) (u:Fin (m+3)→Weyl) (z:ℂ):
    ExteriorAlgebra.map (shiftEta 0 (Fin.last (m+2)) z) (actualMHV m u z)=
      (((edgeA m u+z*edgeB m u)*untouched m u)⁻¹)•Ward.delta8 u:=by
  have H:(0:Fin (m+3))≠Fin.last (m+2):=by
    intro E
    have F:=congrArg Fin.val E
    change 0=m+2 at F
    omega
  unfold actualMHV shiftedPT
  rw [map_smul,actual_delta8 u _ _ H z,actual_shiftedDenom]
end AdS5CFT4.Perturbative.BCFW
#print axioms AdS5CFT4.Perturbative.BCFW.actual_shiftedDenom
#print axioms AdS5CFT4.Perturbative.BCFW.actual_MHV_shift
