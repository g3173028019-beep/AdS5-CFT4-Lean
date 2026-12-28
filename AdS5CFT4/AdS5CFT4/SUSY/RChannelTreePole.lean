import AdS5CFT4.SUSY.RChannelTreeMellinProjection

/-! Actual normalized tree-level p=2 projected Mellin
residue at the first s=2 pole (a=1), from the independent
full physical Witten amplitude. The physical Mandelstam
variable is s=4−2a, hence clearing (s−2)=2(1−a),
not (a−1). For the r-pair cross channel d=1, the same
coefficient is read in the original 12 R basis. No full
OPE spectrum is inferred. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.MixedQuartic

def sCleared(A a c d:ℝ):I6→ℝ:=
 (2*SourceBridge.scale A 2/((1-c)*(1-d))) • numVec a c d
def rCleared(A a c d:ℝ):I6→ℝ:=
 (2*SourceBridge.scale A 2/((1-a)*(1-c))) • numVec a c d

theorem actual_s_clear {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 (2*(1-a)) • actualProjectedVector A a c d=sCleared A a c d:=by
 rw [physical_vector hA a c d hD ha hc hd,sCleared,smul_smul]
 congr 1
 unfold den
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm] <;>ring
theorem actual_r_clear {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 (2*(1-d)) • actualProjectedVector A a c d=rCleared A a c d:=by
 rw [physical_vector hA a c d hD ha hc hd,rCleared,smul_smul]
 congr 1
 unfold den
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm] <;>ring

/-- Exact leading residue in the physical six-harmonic
normalization: only 1,15,20' survive the direct-channel
pole. Their residual polynomials have degrees 2,1,0. -/
def directResidue(A c:ℝ):I6→ℝ:=
 SourceBridge.scale A 2 •
 ![1/6-c*(1-c)/2,(2*c-1)/6,1/6,0,0,0]

/-- The same pole in the crossed r pairing, still resolved
in the original 12 R basis (all six entries generally present). -/
def crossedResidue(A c:ℝ):I6→ℝ:=
 SourceBridge.scale A 2 •
 ![(3*c^2+15*c+2)/120,c*(c+3)/24,(3*c^2+6*c+1)/60,
   (c-1)*(c+1)/60,c*(c-1)/40,(c-2)*(c-1)/120]

theorem evaluate_s(A c:ℝ)(hc0:c≠0)(hc1:c≠1):
 sCleared A 1 c (1-c)=directResidue A c:=by
 funext i
 fin_cases i <;>
  norm_num [sCleared,directResidue,numVec,numCoeff,lab,channelRead,diagCoeff,mixCoeff,Pi.smul_apply,smul_eq_mul] <;>
  field_simp [hc0,sub_ne_zero.mpr hc1.symm] <;>ring
theorem evaluate_r(A c:ℝ)(hc0:c≠0)(hc1:c≠1):
 rCleared A (1-c) c 1=crossedResidue A c:=by
 funext i
 fin_cases i <;>
  norm_num [rCleared,crossedResidue,numVec,numCoeff,lab,channelRead,diagCoeff,mixCoeff,Pi.smul_apply,smul_eq_mul] <;>
  field_simp [hc0,sub_ne_zero.mpr hc1.symm] <;>ring

theorem residue_cross(A c:ℝ):M13 *ᵥ directResidue A c=crossedResidue A c:=by
 rw [directResidue,crossedResidue,Matrix.mulVec_smul]
 congr 1
 funext i
 fin_cases i <;>norm_num [M13,mulVec,dotProduct,Fin.sum_univ_succ] <;>ring
theorem residue_cross_back(A c:ℝ):M13 *ᵥ crossedResidue A c=directResidue A c:=by
 rw [←residue_cross,Matrix.mulVec_mulVec,square13,Matrix.one_mulVec]

/-- Explicitly match the direct physical spin tensor
polynomial (without division at the pole): graviton degree2
singlet, R-current degree1 antisymmetric and scalar 20' constant. -/
theorem direct_residue_spin(A c:ℝ):
 directResidue A c 0=SourceBridge.scale A 2*(c^2-c*(1-c)+(1-c)^2)/6∧
 directResidue A c 1=SourceBridge.scale A 2*(c-(1-c))/6∧
 directResidue A c 2=SourceBridge.scale A 2/6∧
 directResidue A c 3=0∧directResidue A c 4=0∧directResidue A c 5=0:=by
 norm_num [directResidue,Pi.smul_apply,smul_eq_mul]
 constructor <;>try ring <;>simp

#print axioms actual_s_clear
#print axioms actual_r_clear
#print axioms evaluate_s
#print axioms evaluate_r
#print axioms residue_cross
#print axioms direct_residue_spin
end AdS5CFT4.SUSY.RChannel
