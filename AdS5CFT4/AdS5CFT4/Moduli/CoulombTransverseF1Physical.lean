import AdS5CFT4.Moduli.CoulombTransverseF1
/-! Physical source binding: the collinear moving-endpoint
readout applies on a genuinely source-free transverse segment
of the original finite positive D3 background. -/
noncomputable section
namespace AdS5CFT4.Moduli.TransverseF1
open Real Set

theorem actual_multicenter_breathing {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)(α:ℝ)
    {A B:ℝ→D3Transverse}{t ca cb:ℝ}(sep:B t≠A t)
    (DA:HasDerivAt A (ca • (B t-A t)) t)(DB:HasDerivAt B (cb • (B t-A t)) t)
    (reg:∀s∈Icc (0:ℝ) 1,embedding A B t s∉range P):
    let H:=fun s=>multiWarp h P Q (embedding A B t s)
    actual_slice_lag α H (A t) (B t) (ca • (B t-A t)) (cb • (B t-A t))=
      -stringTension α*‖B t-A t‖ ∧
    ∀s∈Icc (0:ℝ) 1, 0< -(gram (H s) (velocity (ca • (B t-A t)) (cb • (B t-A t)) s) (B t-A t)).det ∧
      HasDerivAt (fun r=>embedding A B r s) (velocity (ca • (B t-A t)) (cb • (B t-A t)) s) t ∧
      HasDerivAt (embedding A B t) (B t-A t) s:=by
  dsimp only
  let H:=fun s=>multiWarp h P Q (embedding A B t s)
  have Hp:∀s∈Icc (0:ℝ) 1,0<H s:=fun s hs=>multiWarp_positive Np h0 P Q Qp _ (reg s hs)
  refine ⟨collinear_breathing_action α H (A t) (B t) ca cb Hp,?_⟩
  intro s hs
  refine ⟨?_,actual_embedding_jet DA DB s⟩
  have V:velocity (ca • (B t-A t)) (cb • (B t-A t)) s=((1-s)*ca+s*cb) • (B t-A t):=by
    unfold velocity;rw [smul_smul,smul_smul,add_smul]
  rw [V]
  apply Real.sqrt_pos.mp
  rw [collinear_speed (Hp s hs)]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr sep)

#print axioms actual_multicenter_breathing
end AdS5CFT4.Moduli.TransverseF1
