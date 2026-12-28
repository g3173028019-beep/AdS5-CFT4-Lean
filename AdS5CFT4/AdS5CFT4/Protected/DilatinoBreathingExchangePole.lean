import AdS5CFT4.Protected.DilatinoBreathingExchange
noncomputable section
namespace AdS5CFT4.Protected.DilatinoExchange
open Real Filter
open AdS5CFT4.Protected.DilatinoWitten (sourceC unitSquare physical_first)
open scoped Topology
/-- Prior actually measured regular scalar D4455 Mellin density. The
shifted ab pair contributes the true Gamma (ab) factor 4−S/2,
from independent EqualScalarExchangeMellin s4,r5,d0. -/
def scalarBare(S:ℝ):ℝ:=(π^2*Gamma (7:ℝ)/(2*Gamma (4:ℝ)^2*Gamma (5:ℝ)^2))/(64*(4-S/2))
lemma scalar_pole(S:ℝ)(hS:S<8):scalarBare S=(5*π^2/9216)/(8-S):=by
 have A:Gamma (7:ℝ)=720:=by rw [show (7:ℝ)=((6:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]; norm_num
 have B:Gamma (4:ℝ)=6:=by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]; norm_num
 have C:Gamma (5:ℝ)=24:=by rw [show (5:ℝ)=((4:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]; norm_num
 unfold scalarBare;rw [A,B,C]
 rw [show 4-S/2=(8-S)/2 by ring]
 field_simp [show 4-S/2≠0 by linarith,show 8-S≠0 by linarith]<;>ring
/-- Canonical dimensionless unit-action coupling squared, from
independently checked Lm'_U=−8/3, √(80/3) breathing norm and D3
N²/(8π²) coefficient. Unit external four-spinor correlator removes
C5² from the four source factor C5⁴. -/
def gSquare(N:ℝ):ℝ:=(8/3)^2/((80/3)*(N^2/(8*π^2)))
def unitStrip(N S:ℝ):ℝ:=gSquare N*(sourceC 5)^2*scalarBare S
lemma coupling_read(N:ℝ)(HN:0<N):gSquare N=32*π^2/(15*N^2):=by
 unfold gSquare;field_simp [HN.ne',pi_ne_zero]<;>ring
theorem actual_stripped_pole(N S:ℝ)(HN:0<N)(HS:S<8):unitStrip N S=1/(6*N^2*(8-S)):=by
 unfold unitStrip
 rw [coupling_read N HN,scalar_pole S HS]
 unfold sourceC
 field_simp [HN.ne',pi_ne_zero,show 8-S≠0 by linarith]<;>ring

theorem actual_primary_residue(N:ℝ)(HN:0<N):Tendsto (fun S:ℝ=>(8-S)*unitStrip N S) (𝓝[<] 8) (𝓝 (1/(6*N^2))) :=by
 apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin] with S H
 have E:S<8:=H
 rw [actual_stripped_pole N S HN E]
 field_simp [HN.ne',show 8-S≠0 by linarith]<;>ring
/-- Independent unit Yukawa endpoint vs same-channel normalized pole.
No all-channel superblock assertion; correct half-plane sign. -/
theorem actual_cubic_compare(N:ℝ)(HN:0<N):1/(6*N^2)=(70/9)*unitSquare 1 N (by norm_num):=by
 rw [physical_first N HN];field_simp [HN.ne']<;>ring
#print axioms scalar_pole
#print axioms actual_stripped_pole
#print axioms actual_primary_residue
#print axioms actual_cubic_compare
end AdS5CFT4.Protected.DilatinoExchange
