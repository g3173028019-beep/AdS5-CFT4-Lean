import AdS5CFT4.Moduli.SphereThermalTrace
import AdS4CFT3.CurlIntertwiner

/-! Independent round-S³ differential check on the free on-shell
translation-shell counts. The previous project's compact angular spinor
and transverse-vector matrices really intertwine the metric Dirac/curl
operators on arbitrary quaternion polynomial polarizations. Combine signed
neighboring shells and account for left-spin spectator degeneracy.
No Hilbert-space completeness is newly inferred from one determinant. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open AdS4CFT3.OneLoop.Angular AdS4CFT3.OneLoop.Angular.Vector AdS4CFT3.OneLoop.Frame
open Module Matrix Complex

/-- Both genuinely geometric operators intertwine the independently
constructed angular blocks; the associated *full* characteristic
polynomials include the gauge-longitudinal curl zero branch. -/
theorem physical_angular_blocks (l : ℕ) (x y t : ℂ) {q : H} (hq : ‖q‖=1) :
    (∀ b : Raw l,geometricDirac (spinOrb x y b) q =
      (fun a ↦ ∑z : Fin (l+1),diracMatrix l (a,z) b*orbital x y z q)) ∧
    (∀ (b : Fin 3) (r : Fin (l+1)),geoCurl (polarForm b (orbital x y r)) q =
      basisMix (synthesizedRow x y 0 b r q) (synthesizedRow x y 1 b r q) (synthesizedRow x y 2 b r q)) ∧
    (spectralMatrix t (diracMatrix l)).det =
      (t-((l:ℂ)+3/2))^(l+2)*(t+((l:ℂ)+1/2))^l ∧
    (spectralMatrix t (curlMatrix l)).det =
      (t-((l:ℂ)+2))^(l+3)*t^(if l=0 then 0 else l+1)*(t+(l:ℂ))^(l-1) :=
  ⟨fun b ↦ dirac_intertwines x y b hq,fun b r ↦ curl_intertwines x y b r hq,
    dirac_spectral_polynomial l t,curl_spectral_polynomial l t⟩

/-- At energy n+3/2 the + Dirac shell l=n and − shell l=n+1 contribute;
at energy n+2 the ± curl shells are respectively l=n and l=n+2.
Left spectator dimension is l+1. Compare to the fully verified on-shell
cylinder singleton, keeping the longitudinal zero mode out. -/
theorem sphere_to_singleton_counts (n : ℕ) :
    finrank ℂ (descend 1 0 n)+finrank ℂ (descend 0 1 n)=
      (n+2)*(n+1)+(n+1)*(n+1+1) ∧
    finrank ℂ (descend 2 0 n)+finrank ℂ (descend 0 2 n)=
      (n+3)*(n+1)+(n+2-1)*(n+2+1) := by
  rw [(free_shells n).2.1,(free_shells n).2.2]
  rw [show n+2-1=n+1 by omega]
  exact ⟨by ring,by ring⟩

#print axioms physical_angular_blocks
#print axioms sphere_to_singleton_counts
end AdS5CFT4.Moduli.Letters
