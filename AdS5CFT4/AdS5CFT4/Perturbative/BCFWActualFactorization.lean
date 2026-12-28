import AdS5CFT4.Perturbative.BCFWLowerState
/-! # Actual adjacent MHV factorization residue.
The anti-MHV three-point tree and MHV lower tree forms are explicit
physical inputs. Their true product summed over the internal N=4
supermultiplet by actual Berezin contraction, divided by the affine
channel determinant slope, equals the actual residue of the original
shifted MHV expression. The proof concerns this generic adjacent MHV
tree sector, not a general recursion assumption for interacting loops
or arbitrary helicity amplitudes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual Berezin
def lowerExt (m:ℕ) (u:Fin (m+3)→Weyl):ℕ→Weyl:=extend (by omega) (lowerU m u)
def lowerDenom (m:ℕ) (u:Fin (m+3)→Weyl):ℂ:=
  ∏k∈range (m+2),angle (lowerExt m u k) (lowerExt m u (k+1))
theorem lowerExt_mid (m:ℕ) (u:Fin (m+3)→Weyl) (k:ℕ) (K:k<m+2):
    lowerExt m u k=orig m u (k+1):=by
  have K':k+1<m+3:=by omega
  simp [lowerExt,lowerU,orig,extend,K,K']
theorem lowerExt_end (m:ℕ) (u:Fin (m+3)→Weyl):lowerExt m u (m+2)=u 1:=by
  unfold lowerExt
  rw [extend_close]
  simp [extend,lowerU]
theorem lowerDenom_compute (m:ℕ) (u:Fin (m+3)→Weyl):
    lowerDenom m u=(∏k∈range (m+1),angle (orig m u (k+1)) (orig m u (k+2)))*
      angle (u (Fin.last (m+2))) (u 1):=by
  unfold lowerDenom
  rw [prod_range_succ,lowerExt_end,lowerExt_mid m u (m+1) (by omega),orig_last]
  congr 1
  apply prod_congr rfl
  intro k K
  have H:=mem_range.mp K
  rw [lowerExt_mid m u k (by omega),lowerExt_mid m u (k+1) (by omega)]
theorem untouched_shifted (m:ℕ) (u:Fin (m+3)→Weyl) (A:edgeA m u≠0):
    untouched m u=∏k∈range (m+2),angle (orig m u (k+1)) (orig m u (k+2)):=by
  let f:=fun k:ℕ=>angle (orig m u k) (orig m u (k+1))
  have F:f 0=edgeA m u:=by dsimp [f,edgeA];rw [orig_zero,orig_one]
  have H: f 0*untouched m u=∏k∈range (m+3),f k:=
    mul_prod_erase _ _ (mem_range.mpr (by omega))
  rw [prod_range_succ',mul_comm _ (f 0)] at H
  exact mul_left_cancel₀ (F.symm ▸ A) H
theorem actual_lowerDenom_relation (m:ℕ) (u:Fin (m+3)→Weyl)
    (A:edgeA m u≠0) (B:edgeB m u≠0) (U:u 1 0≠0):
    untouched m u=collinearT m u*lowerDenom m u:=by
  rw [untouched_shifted m u A,prod_range_succ,lowerDenom_compute,orig_last,orig_end,orig_zero]
  have H:angle (u (Fin.last (m+2))) (u 0)=
      angle (u (Fin.last (m+2))) (adj m u (poleZ m u) 0):=by
    rw [adj_zero]
    unfold angle
    ring
  rw [H,actual_pole_collinear m u B U]
  have E:angle (u (Fin.last (m+2))) (collinearT m u•u 1)=
      collinearT m u*angle (u (Fin.last (m+2))) (u 1):=by simp [angle];ring
  rw [E]
  ring
theorem actual_channel_slope (m:ℕ) (u v:Fin (m+3)→Weyl) (z:ℂ):
    (mom (adj m u z 0) (v 0)+mom (u 1) (v 1)).det=
      (edgeA m u+z*edgeB m u)*angle (v 0) (v 1):=by
  rw [actual_pair_square,←orig_one m u,←adj_mid m u z 1 (by omega) (by omega),actual_outgoing]
def antiLeft (m:ℕ) (u v:Fin (m+3)→Weyl):A (Ward.LegVector (m+3)):=
  (angle (v 0) (v 1)/collinearT m u)•D (daughterF m u)
def lowerRight (m:ℕ) (u:Fin (m+3)→Weyl):A (Ward.LegVector (m+3)):=
  (lowerDenom m u)⁻¹•ExteriorAlgebra.map (lowerEmbed m) (Ward.delta8 (lowerU m u))
def sewRead (m:ℕ) (P:A (Ward.LegVector (m+3))):Ward.SuperPoly (m+3):=
  ExteriorAlgebra.map (LinearMap.fst ℂ (Ward.LegVector (m+3)) RVector) (read4 P)
theorem sewRead_smul (m:ℕ) (c:ℂ) (P:A (Ward.LegVector (m+3))):
    sewRead m (c•P)=c•sewRead m P:=by
  unfold sewRead read4 contract
  simp [map_smul]
theorem scalar_factorization (m:ℕ) (u v:Fin (m+3)→Weyl)
    (A₀:edgeA m u≠0) (B:edgeB m u≠0) (U:u 1 0≠0)
    (R:untouched m u≠0) (V:angle (v 0) (v 1)≠0):
    (edgeB m u*angle (v 0) (v 1))⁻¹*((angle (v 0) (v 1)/collinearT m u)*(lowerDenom m u)⁻¹)=
      (edgeB m u*untouched m u)⁻¹:=by
  have T:=actual_lowerDenom_relation m u A₀ B U
  have NT:collinearT m u≠0:=fun H=>R (by rw [T,H,zero_mul])
  have NR:lowerDenom m u≠0:=fun H=>R (by rw [T,H,mul_zero])
  rw [T]
  field_simp
set_option backward.isDefEq.respectTransparency false in
theorem actual_factorization_residue (m:ℕ) (u v:Fin (m+3)→Weyl)
    (A₀:edgeA m u≠0) (B:edgeB m u≠0) (U:u 1 0≠0)
    (R:untouched m u≠0) (V:angle (v 0) (v 1)≠0):
    (edgeB m u*angle (v 0) (v 1))⁻¹•sewRead m (antiLeft m u v*lowerRight m u)=
      (edgeB m u*untouched m u)⁻¹•
        Ward.delta8 (shiftU u 0 (Fin.last (m+2)) (poleZ m u)):=by
  have E:sewRead m (D (daughterF m u)*ExteriorAlgebra.map (lowerEmbed m) (Ward.delta8 (lowerU m u)))=
      Ward.delta8 (shiftU u 0 (Fin.last (m+2)) (poleZ m u)):=actual_lower_sewing m u B U
  unfold antiLeft lowerRight
  simp only [smul_mul_assoc,mul_smul_comm,sewRead_smul,smul_smul]
  rw [E]
  have G:(edgeB m u*angle (v 0) (v 1))⁻¹*((angle (v 0) (v 1)/collinearT m u)*(lowerDenom m u)⁻¹)=
    (edgeB m u*untouched m u)⁻¹:=scalar_factorization m u v A₀ B U R V
  rw [show (edgeB m u*angle (v 0) (v 1))⁻¹*((lowerDenom m u)⁻¹*(angle (v 0) (v 1)/collinearT m u))=
    (edgeB m u*angle (v 0) (v 1))⁻¹*((angle (v 0) (v 1)/collinearT m u)*(lowerDenom m u)⁻¹) by ring,G]
end AdS5CFT4.Perturbative.BCFW
#print axioms AdS5CFT4.Perturbative.BCFW.actual_factorization_residue
