import AdS5CFT4.Perturbative.MHVSoftGrassmannSeries

/-! Exact leading/subleading Laurent coefficients of the
selected tree super-MHV expression. The remainder is a
finite exterior polynomial on the regular bracket
patch. This is the direct MHV specialization of the
supersymmetric inverse-soft shift, not a proof of the
universal non-MHV or integrated-loop soft theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVSoft
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
variable {n:ℕ}

def softScale (u:Fin (n+1)→Weyl)(s:Weyl):ℂ:=
  (openChain u*angle (u (Fin.last n)) s*angle s (u 0))⁻¹

def leadingSoft(u:Fin (n+1)→Weyl)(s:Weyl):Ward.SuperPoly (n+2):=
  softScale u s • Ward.delta8 (softU u s 0)

def subleadingSoft(u:Fin (n+1)→Weyl)(s:Weyl):Ward.SuperPoly (n+2):=
  softScale u s • firstInsertion u s

def regularSoft(u:Fin (n+1)→Weyl)(s:Weyl)(ε:ℂ):Ward.SuperPoly (n+2):=
  softScale u s • higherInsertion u s ε

theorem exact_soft_laurent(u:Fin (n+1)→Weyl)(s:Weyl)(ε:ℂ)
    (HA:angle (u (Fin.last n)) s≠0)(HB:angle s (u 0)≠0)
    (HD:openChain u≠0)(E:ε≠0):
    amplitude (softU u s ε)=(ε^2)⁻¹ • leadingSoft u s+
      ε⁻¹ • subleadingSoft u s+regularSoft u s ε:=by
  unfold amplitude leadingSoft subleadingSoft regularSoft
  rw [actual_soft_two_coefficients,actual_soft_cyclic,smul_add,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul]
  unfold softScale
  have L:(openChain u*(ε^2*angle (u (Fin.last n)) s*angle s (u 0)))⁻¹=
      (ε^2)⁻¹*(openChain u*angle (u (Fin.last n)) s*angle s (u 0))⁻¹:=by
    field_simp [HA,HB,HD,E]
  have S:(openChain u*(ε^2*angle (u (Fin.last n)) s*angle s (u 0)))⁻¹*ε=
      ε⁻¹*(openChain u*angle (u (Fin.last n)) s*angle s (u 0))⁻¹:=by
    field_simp [HA,HB,HD,E]
  have R:(openChain u*(ε^2*angle (u (Fin.last n)) s*angle s (u 0)))⁻¹*ε^2=
      (openChain u*angle (u (Fin.last n)) s*angle s (u 0))⁻¹:=by
    field_simp [HA,HB,HD,E]
  rw [S,R,L]

theorem leading_inverse_soft(u:Fin (n+1)→Weyl)(s:Weyl)
    (H:angle (u (Fin.last n)) (u 0)≠0)
    (HA:angle (u (Fin.last n)) s≠0)(HB:angle s (u 0)≠0)(HD:openChain u≠0):
    leadingSoft u s=softFactor (u (Fin.last n)) (u 0) s •
      ExteriorAlgebra.map (liftEta u s (Fin.last n) 0 0) (amplitude u):=by
  unfold leadingSoft amplitude
  rw [map_smul,actual_soft_delta8 u s (Fin.last n) 0 H,smul_smul,cyclic_hard]
  congr 1
  unfold softScale softFactor
  field_simp [H,HA,HB,HD]
  <;>ring

#print axioms exact_soft_laurent
#print axioms leading_inverse_soft
end AdS5CFT4.Perturbative.MHVSoft
