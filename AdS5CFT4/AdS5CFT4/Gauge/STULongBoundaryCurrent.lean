import AdS5CFT4.Gauge.STULongDualSource
/-! Source/response distinction under true Maxwell dualization.
At a finite cutoff, radial axion flux is the tangential Maxwell
curl, and the physical bare canonical current is the transverse
dual boundary gradient. Local renormalizing contact terms are
not asserted to vanish for arbitrary sourced modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set
open scoped Topology
def canonicalPi(M:Base)(P:Pert)(B x q ε:ℝ)(a:N):ℝ:=
  -(M.ρ*volRatio M P ε)*coupling (B+ε*P.db) (x+ε*P.dx)*raiseDual M P B x q ε 1 a
theorem actual_canonical_time(M:Base)(P:Pert)(B x q:ℝ){ε:ℝ}(hp:0<detRatio M P ε):
    canonicalPi M P B x q ε 0= -(q+ε*P.dz):=by
  unfold canonicalPi raiseDual
  rw [reciprocal_coupling]
  norm_num [dualCurrent,F,thetaPath,η]
  have V:=volume_identity M P hp
  have Z:coupling (B+ε*P.db) (x+ε*P.dx)≠0:=exp_ne_zero _
  field_simp [M.ρpos.ne',V.1.ne',Z] <;>ring
theorem actual_canonical_space(M:Base)(P:Pert)(B x q:ℝ){ε:ℝ}(hp:0<detRatio M P ε):
    canonicalPi M P B x q ε 2= ε*P.dt:=by
  unfold canonicalPi raiseDual
  rw [reciprocal_coupling]
  norm_num [dualCurrent,F,thetaPath,η]
  have V:=volume_identity M P hp
  have Z:coupling (B+ε*P.db) (x+ε*P.dx)≠0:=exp_ne_zero _
  field_simp [M.ρpos.ne',V.1.ne',Z] <;>ring
def boundaryCurl(s k aT az:ℂ):ℂ:=s*az-Complex.I*k*aT
def sourceF(s k:ℂ)(aT az:ℝ→ℂ)(t r l:ℝ):ℂ:=
  deriv (fun t=>wave s k az t r l) t-deriv (wave s k aT t r) l
theorem actual_source_fourier(s k:ℂ)(aT az:ℝ→ℂ)(t r l:ℝ):
    sourceF s k aT az t r l=phase s k t l*boundaryCurl s k (aT r) (az r):=by
  unfold sourceF boundaryCurl
  rw [(time_jet s k az t r l).deriv,(space_jet s k aT t r l).deriv]
  unfold wave;ring
theorem zero_source_iff_pure_gauge(s k aT az:ℂ)(nonzero:s≠0∨k≠0):
    boundaryCurl s k aT az=0↔∃χ:ℂ,aT=s*χ∧az=Complex.I*k*χ:=by
  constructor
  · intro E
    unfold boundaryCurl at E
    by_cases S:s=0
    · have K:k≠0:=nonzero.resolve_left (not_not.mpr S)
      have IK:Complex.I*k≠0:=mul_ne_zero Complex.I_ne_zero K
      have T:aT=0:=by
        rw [S,zero_mul,zero_sub,neg_eq_zero] at E
        exact (mul_eq_zero.mp E).resolve_left IK
      refine ⟨az/(Complex.I*k),by simp [S,T],?_⟩
      field_simp [IK]
    · refine ⟨aT/s,by field_simp [S],?_⟩
      field_simp [S];linear_combination E
  · rintro ⟨χ,rfl,rfl⟩
    unfold boundaryCurl;ring
def FourierPi(s k ψ:ℂ): ℂ × ℂ :=(-Complex.I*k*ψ,s*ψ)
theorem true_boundary_Ward(s k ψ:ℂ):
    s*(FourierPi s k ψ).1+Complex.I*k*(FourierPi s k ψ).2=0:=by
  unfold FourierPi;ring
theorem source_limit_iff(s k:ℂ)(aT az flux:ℝ→ℂ)(a0 z0 f0:ℂ)
    (A:Tendsto aT atTop (𝓝 a0))(Z:Tendsto az atTop (𝓝 z0))(F0:Tendsto flux atTop (𝓝 f0))
    (fromDual:∀ᶠ r in atTop,boundaryCurl s k (aT r) (az r)= -flux r)(NK:s≠0∨k≠0):
    f0=0↔∃χ:ℂ,a0=s*χ∧z0=Complex.I*k*χ:=by
  have E:Tendsto (fun r=>boundaryCurl s k (aT r) (az r)) atTop (𝓝 (boundaryCurl s k a0 z0)):=
    (tendsto_const_nhds.mul Z).sub (tendsto_const_nhds.mul A)
  have EQ:(fun r=>boundaryCurl s k (aT r) (az r))=ᶠ[atTop](fun r=> -flux r):=fromDual
  have D:=tendsto_nhds_unique E (F0.neg.congr' EQ.symm)
  rw [←zero_source_iff_pure_gauge s k a0 z0 NK,D,neg_eq_zero]
#print axioms actual_canonical_time
#print axioms actual_canonical_space
#print axioms actual_source_fourier
#print axioms source_limit_iff
end AdS5CFT4.Gauge.STULongDual
