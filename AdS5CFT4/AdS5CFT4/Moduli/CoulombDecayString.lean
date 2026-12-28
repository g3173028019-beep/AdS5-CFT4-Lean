import AdS5CFT4.Moduli.CoulombDecayKinematics
/-! Independent physical F1 string realization: exact energy minima
using the original warped induced worldsheet on every regular
multicenter region. A two-string channel consists of separately
minimized strings ending at the intermediate D3 center, not a
single globally differentiable worldsheet at the corner. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Set

def scaledPositions {N:ℕ}(g:ℝ)(x:Positions N):Positions N:=fun i I=>g*x i I

def f1Channels {N:ℕ}(g gs α h:ℝ)(x:Positions N)(a b:Fin N):Set ℝ:=
  staticStringEnergies α h (fun i=>branePosition α (scaledPositions g x i))
    (fun _=>d3Charge gs α 1)
    (branePosition α (scaledPositions g x a)) (branePosition α (scaledPositions g x b))

theorem physical_string_isLeast {N:ℕ}(Np:0<N){g gs α h:ℝ}
    (gp:0<g)(gsp:0<gs)(ap:0<α)(h0:0≤h)(x:Positions N){a b:Fin N}
    (ab:point x a≠point x b):
    IsLeast (f1Channels g gs α h x a b) (physicalMass g x a b):=by
  have sep:branePosition α (scaledPositions g x a)≠branePosition α (scaledPositions g x b):=by
    intro E
    have F:=open_string_mass ap (scaledPositions g x) a b
    rw [E,sub_self,norm_zero,mul_zero] at F
    have P:=physical_root_mass_pos gp x ab
    change 0=physicalMass g x a b at F
    exact P.ne' F.symm
  exact W_mass_static_minimum Np gsp ap h0 (scaledPositions g x) a b sep

def twoStringChannels {N:ℕ}(g gs α h:ℝ)(x:Positions N)(a b c:Fin N):Set ℝ:=
  {E | ∃ E₁∈f1Channels g gs α h x a b, ∃ E₂∈f1Channels g gs α h x b c,E=E₁+E₂}

theorem split_strings_isLeast {N:ℕ}(Np:0<N){g gs α h:ℝ}
    (gp:0<g)(gsp:0<gs)(ap:0<α)(h0:0≤h)(x:Positions N){a b c:Fin N}
    (ab:point x a≠point x b)(bc:point x b≠point x c):
    IsLeast (twoStringChannels g gs α h x a b c)
      (physicalMass g x a b+physicalMass g x b c):=by
  have M:=physical_string_isLeast Np gp gsp ap h0 x ab
  have K:=physical_string_isLeast Np gp gsp ap h0 x bc
  refine ⟨⟨_,M.1,_,K.1,rfl⟩,?_⟩
  rintro E ⟨E₁,h₁,E₂,h₂,rfl⟩
  exact add_le_add (M.2 h₁) (K.2 h₂)

theorem direct_split_string_threshold {N:ℕ}(Np:0<N){g gs α h:ℝ}
    (gp:0<g)(gsp:0<gs)(ap:0<α)(h0:0≤h)(x:Positions N){a b c:Fin N}
    (ab:point x a≠point x b)(bc:point x b≠point x c)(ac:point x a≠point x c):
    ∃ E D,
      IsLeast (f1Channels g gs α h x a c) E ∧
      IsLeast (twoStringChannels g gs α h x a b c) D ∧
      E≤D ∧ (E=D ↔ between (point x a) (point x b) (point x c)):=by
  exact ⟨_,_,physical_string_isLeast Np gp gsp ap h0 x ac,
    split_strings_isLeast Np gp gsp ap h0 x ab bc,mass_triangle gp x a b c,
    mass_equality_iff_segment gp x ab bc⟩

#print axioms physical_string_isLeast
#print axioms direct_split_string_threshold
end AdS5CFT4.Moduli.StaticForce
