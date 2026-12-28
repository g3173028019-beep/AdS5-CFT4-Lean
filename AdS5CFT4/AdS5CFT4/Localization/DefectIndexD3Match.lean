import AdS5CFT4.Localization.DefectIndexD3BPS
import AdS5CFT4.Localization.DefectIndexModular
/-! # Genuine matching exponent, without erasing the finite-rank shift
The classical probe has flux N+1, whereas the exact finite-rank
surface index of gauge rank N+1 has N factors in each residue.
The separately integrated classical action and localized modular
phase agree per unit rank. The ratio N/(N+1) is explicit; we do not
claim that the full quantum D3 action equals the finite-rank index.
-/
open Complex
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexD3Match
open DefectIndexD3Radial DefectIndexD3BPS DefectIndexModular DefectIndexTheta
theorem phase_dictionary(N:ℕ)(a b t:ℂ)(A:AA a t≠0)(B:BB b t≠0)
    (C:CC a b t≠0)(D:DD a b t≠0)(E:EE a b t≠0)(U:a^2≠1)(Z:b^2-t^2≠0)(U1:1-a≠0)
    (u:Fin (N+1)→ℂ):
    normalized (σ a b t) (τ a b t) u=
      Complex.exp ((N:ℂ)/(N+1:ℂ)*renExpr a b (-t^2) (charge a b t) (phi a b t)
        (beta a b t) (N+1))*index (σ a b t) (τ a b t) u:=by
  have Q:(N+1:ℂ)≠0:=by exact_mod_cast (Nat.succ_ne_zero N)
  have S0:σ a b t≠0:=by rw [sigma_formula a b t A C D E];exact div_ne_zero (mul_ne_zero U1 B) D
  have W:(N:ℂ)/(N+1:ℂ)*renExpr a b (-t^2) (charge a b t) (phi a b t) (beta a b t) (N+1)=
      2*(Real.pi:ℂ)*Complex.I*(-(N:ℂ)*phase (σ a b t) (τ a b t)):=by
    rw [finite_BPS (N+1) a b t A B C D E U Z U1]
    unfold phase
    push_cast
    field_simp [Q,S0] <;>ring
  unfold normalized exp2
  rw [W]
#print axioms phase_dictionary
end AdS5CFT4.Localization.DefectIndexD3Match
