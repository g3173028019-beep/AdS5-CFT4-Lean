import AdS5CFT4.SUSY.SchurAdS3Current
/-! Separated non-Abelian second response of the classical CS flatness
equation ∂bar A_z=∂z A_bar+[A_z,A_bar]. For an ordered pair of distinct
point sources, each first response is evaluated only at the other
source (never its singular support), and the previously normalized
Cauchy potential inverts the two cross-source terms. Use source
coordinate j=-A_bar; the conjugate current readout changes sign with
that coordinate, so its two-point pairing is unchanged. The result is
the universal rational Ward three-point structure in this source basis;
general nonlinear continuous sources/contact distributions stay open. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Real Matrix Complex
def firstSource {n:ℕ}(w z:ℂ)(T:Col n):Col n:=(-response w z) • T
def secondSource {n:ℕ}(u v z:ℂ)(T U:Col n):Col n:=
 (-potential u z) • cm (firstSource v u U) T+
 (-potential v z) • cm (firstSource u v T) U
lemma comm_swap {n:ℕ}(T U:Col n):cm U T= -cm T U:=by unfold cm;abel
theorem actual_second_source {n:ℕ}{u v z:ℂ}(UV:u≠v)(ZU:z≠u)(ZV:z≠v)(T U:Col n):
 secondSource u v z T U=(1/((π:ℂ)^2*(u-v)*(z-u)*(z-v))) • cm T U:=by
 unfold secondSource firstSource potential response
 rw [cm_scale_l,cm_scale_l,comm_swap U T]
 simp only [smul_smul,smul_neg,←add_smul,←neg_smul]
 have Huv:u-v≠0:=sub_ne_zero.mpr UV
 have Hvu:v-u≠0:=sub_ne_zero.mpr UV.symm
 have Hzu:z-u≠0:=sub_ne_zero.mpr ZU
 have Hzv:z-v≠0:=sub_ne_zero.mpr ZV
 have HP:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 congr 1
 field_simp [Huv,Hvu,Hzu,Hzv,HP]
 ring
/-- Conjugate readout in j=-Abar coordinates. -/
def readNegativeSource {n:ℕ}(k:ℂ)(H M:Col n):ℂ:= -k*pair H M
def secondWard {n:ℕ}(k u v z:ℂ)(H T U:Col n):ℂ:=
 (π:ℂ)^2*readNegativeSource k H (secondSource u v z T U)
def affineMetric {n:ℕ}(T U:Col n):ℂ:= -pair T U
theorem actual_three_point {n:ℕ}(k:ℂ){u v z:ℂ}(UV:u≠v)(ZU:z≠u)(ZV:z≠v)(H T U:Col n):
 secondWard k u v z H T U=k*affineMetric H (cm T U)/((u-v)*(z-u)*(z-v)):=by
 unfold secondWard readNegativeSource affineMetric
 rw [actual_second_source UV ZU ZV,pair_scale_r]
 have HP:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 field_simp [HP,sub_ne_zero.mpr UV,sub_ne_zero.mpr ZU,sub_ne_zero.mpr ZV] <;>ring
/-- The invariant form identifies the opposite residue required by the
two singular Ward channels; no basis-dependent structure constants. -/
theorem metric_cyclic {n:ℕ}(H T U:Col n):
 affineMetric H (cm T U)=affineMetric (cm H T) U:=by
 unfold affineMetric
 have A:pair (cm H T) U=alt U H T:=pair_swap _ _
 rw [A,←alt,alt_cyclic2 H T U]
theorem ward_rational {n:ℕ}(k:ℂ){u v z:ℂ}(UV:u≠v)(ZU:z≠u)(ZV:z≠v)(H T U:Col n):
 secondWard k u v z H T U=
 k*affineMetric (cm H T) U/((z-u)*(u-v)^2)+
 k*affineMetric (cm H U) T/((z-v)*(u-v)^2):=by
 rw [actual_three_point k UV ZU ZV,←metric_cyclic H T U,←metric_cyclic H U T,comm_swap U T]
 simp [affineMetric,pair,mul_neg,trace_neg]
 field_simp [sub_ne_zero.mpr UV,sub_ne_zero.mpr ZU,sub_ne_zero.mpr ZV] <;>ring
#print axioms actual_second_source
#print axioms actual_three_point
#print axioms ward_rational
end AdS5CFT4.SUSY.SchurBulk
