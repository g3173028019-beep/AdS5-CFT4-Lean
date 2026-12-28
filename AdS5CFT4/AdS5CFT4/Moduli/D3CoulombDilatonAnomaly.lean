import AdS5CFT4.Moduli.D3CoulombDilatonJet
import AdS5CFT4.Gauge.AnomalyLedger
/-! Coulomb breaking and the independent Euler-anomaly dictionary.
Komargodski–Schwimmer arXiv:1107.3987 v2 eqs.(2.13),(3.2) supply
the physical WZ flat action (their a includes 1/(16π²)); the
project convention has <T>= (c W²−a E4)/(16π²).
The actual compensator free wave makes the unknown independent
four-derivative invariant κ(□τ−(∂τ)²)² vanish. The D3 DBI quartic
coefficient then selects Δa=N/2, equal to the independent finite
colour anomaly difference. This is a classical probe readout and
explicit anomaly input, not a proof of quantum SYM protection. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open AdS5CFT4.Gauge.Anomaly
open Real Filter Set
open scoped Topology

def flatWZ(Δa:ℝ)(T:Scalar4)(x:Vec):ℝ:=
    Δa/(16*Real.pi^2)*(4*minkNorm (T.d x)*box (T.h x)-2*(minkNorm (T.d x))^2)
def flatInvariant(κ:ℝ)(T:Scalar4)(x:Vec):ℝ:=
    κ*(box (T.h x)-minkNorm (T.d x))^2

theorem WZ_on_actual_shell {f:ℝ}(fp:0<f)(T:Scalar4)(x:Vec)(Δa κ:ℝ)
    (shell:box ((radialScalar f T).h x)=0):
    flatWZ Δa T x=Δa/(8*Real.pi^2)*(minkNorm (T.d x))^2 ∧ flatInvariant κ T x=0:=by
  have e:box (T.h x)=minkNorm (T.d x):=(on_shell_compensator f fp T x).mp shell
  unfold flatWZ flatInvariant
  rw [e,sub_self]
  constructor <;>ring

def UVsu(N:ℕ):ℝ:=(freeA (adjointDim (N+1)):ℝ)
def IRsu(N:ℕ):ℝ:=(freeA (adjointDim N):ℝ)+(freeA 1:ℝ)
def UVu(N:ℕ):ℝ:=(freeA ((N+1)^2):ℝ)
def IRu(N:ℕ):ℝ:=(freeA (N^2):ℝ)+(freeA 1:ℝ)

theorem finite_colour_anomaly_split (N:ℕ)(Np:0<N):
    UVsu N-IRsu N=(N:ℝ)/2 ∧ UVu N-IRu N=(N:ℝ)/2:=by
  have u:(adjointDim (N+1):ℝ)+1=((N+1:ℕ):ℝ)^2:=by
    exact_mod_cast actual_adjoint_rank (N+1) (by omega)
  have v:(adjointDim N:ℝ)+1=(N:ℝ)^2:=by exact_mod_cast actual_adjoint_rank N Np
  unfold UVsu IRsu UVu IRu
  simp_rw [(free_count _).1]
  push_cast at *
  constructor <;>nlinarith only [u,v]

theorem physical_rank_split (N:ℕ)(Np:0<N)(aUV aIR:ℝ)
    (uv:aUV=UVsu N)(ir:aIR=IRsu N):aUV-aIR=(N:ℝ)/2:=by
  rw [uv,ir]
  exact (finite_colour_anomaly_split N Np).1

theorem actual_anomaly_matching {gs α L f:ℝ}(gp:0<gs)(ap:0<α)(lp:0<L)(fp:0<f)
    (N:ℕ)(Np:0<N)(T:Scalar4)(x:Vec)
    (flux:magneticFiveFlux gs 1 (L^4) (scaleField f T x)=(2*Real.pi)^4*α^2*N)
    (shell:box ((radialScalar f T).h x)=0)(κ:ℝ):
    Tendsto (fun s:ℝ=>(probeLag (Probe4.tension3 gs α) L (scaleField f T x)
       (fun i=> -(scaleField f T x)*s*T.d x i)+
       Probe4.tension3 gs α*(scaleField f T x)^2*minkNorm (T.d x)*s^2/2)/s^4)
      (𝓝[≠]0) (𝓝 (flatWZ (UVsu N-IRsu N) T x+flatInvariant κ T x)):=by
  have rp:0<scaleField f T x:=by unfold scaleField;positivity
  have h:=D3_flux_quartic gp ap lp rp N flux (T.d x)
  obtain ⟨e,j⟩:=WZ_on_actual_shell fp T x (UVsu N-IRsu N) κ shell
  rw [e,j,add_zero,(finite_colour_anomaly_split N Np).1]
  convert h using 2
  ring

/-- The same local readout identifies the anomaly coefficient
uniquely on any non-null compensator gradient in the selected
leading on-shell derivative regime. -/
theorem coefficient_unique {f:ℝ}(fp:0<f)(T:Scalar4)(x:Vec)(shell:box ((radialScalar f T).h x)=0)
    (nonNull:minkNorm (T.d x)≠0)(N:ℕ)(Δa:ℝ):
    flatWZ Δa T x=(N:ℝ)/(16*Real.pi^2)*(minkNorm (T.d x))^2 ↔ Δa=(N:ℝ)/2:=by
  rw [(WZ_on_actual_shell fp T x Δa 0 shell).1]
  constructor
  · intro h
    have e:=mul_right_cancel₀ (pow_ne_zero 2 nonNull) h
    field_simp [Real.pi_ne_zero] at e
    linarith
  · intro h;rw [h];ring

#print axioms finite_colour_anomaly_split
#print axioms actual_anomaly_matching
#print axioms coefficient_unique
end AdS5CFT4.Moduli.CoulombDilaton
