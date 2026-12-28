import AdS5CFT4.Perturbative.DefectFunnelMPS
import AdS5CFT4.Perturbative.QuarterBPSReadout
import AdS5CFT4.Perturbative.QuarterBPSWiredNorm

/-! Exact selected nonprotected K=Tr(X²Z²−XZXZ) one-point
coefficient in the D3-D5 rank-jump background. Its actual
finite-N free Gram and original color one-loop eigenstate
were independently measured in QuarterBPSNorm/QuarticSpectrum;
reuse these rather than a planar Bethe norm assumption.
The result uses only the classical fuzzy-funnel background
on the defect side, not a massive-string D5 probe vertex. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Protected
open AdS5CFT4.Localization.RankJumpNahm
open BargmannTransport
open scoped ComplexConjugate

theorem literal_trace_comm_square {ι:Type*}[Fintype ι][DecidableEq ι](A B:Matrix ι ι ℂ):
    ((A*B-B*A)*(A*B-B*A)).trace=
      -2*((A*A*B*B).trace-(A*B*A*B).trace):=by
  have E1:((A*B)*(B*A)).trace=(A*A*B*B).trace:=by
    calc
      _=((A*B*B)*A).trace:=by congr 1;noncomm_ring
      _=(A*(A*B*B)).trace:=Matrix.trace_mul_comm _ _
      _=_:=by congr 1;noncomm_ring
  have E2:((B*A)*(A*B)).trace=(A*A*B*B).trace:=by
    calc
      _=(B*(A*A*B)).trace:=by congr 1;noncomm_ring
      _=((A*A*B)*B).trace:=Matrix.trace_mul_comm _ _
      _=_:=by noncomm_ring
  have E3:((B*A)*(B*A)).trace=(A*B*A*B).trace:=by
    calc
      _=((B*A*B)*A).trace:=by congr 1;noncomm_ring
      _=(A*(B*A*B)).trace:=Matrix.trace_mul_comm _ _
      _=_:=by congr 1;noncomm_ring
  have E4:((A*B)*(A*B)).trace=(A*B*A*B).trace:=by congr 1;noncomm_ring
  simp only [sub_mul,mul_sub,Matrix.trace_sub,E1,E2,E3,E4]
  ring

theorem actual_cartan_trace(k:ℕ):((Z k)*(Z k)).trace=(k:ℂ)*((k:ℂ)^2-1)/12:=by
  simpa [phi,pow_two] using (AdS5CFT4.Localization.RankJumpMoment.actual k 1)

theorem true_K_MPS(k:ℕ):
    mps k [false,false,true,true]-mps k [false,true,false,true]=
      (k:ℂ)*((k:ℂ)^2-1)/24:=by
  have H:=literal_trace_comm_square (Localization.RankJumpNahm.X k) (Y k)
  have C:(((Localization.RankJumpNahm.X k)*(Y k)-(Y k)*(Localization.RankJumpNahm.X k))*((Localization.RankJumpNahm.X k)*(Y k)-(Y k)*(Localization.RankJumpNahm.X k))).trace=
      -((Z k)*(Z k)).trace:=by
    change (Localization.RankJumpNahm.comm (Localization.RankJumpNahm.X k) (Y k)*Localization.RankJumpNahm.comm (Localization.RankJumpNahm.X k) (Y k)).trace=_
    rw [XY,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show Complex.I*Complex.I= -1 by rw [←pow_two,Complex.I_sq],
      Matrix.trace_smul,neg_one_smul]
  rw [C,actual_cartan_trace] at H
  have L : chainProduct k [false,false,true,true] = (Localization.RankJumpNahm.X k)*(Localization.RankJumpNahm.X k*((Y k)*(Y k))) := by
    rw [chain_word]
    simp [valueWord]
  have R : chainProduct k [false,true,false,true] = (Localization.RankJumpNahm.X k)*(Y k*((Localization.RankJumpNahm.X k)*(Y k))) := by
    rw [chain_word]
    simp [valueWord]
  unfold mps; rw [L,R]
  simp only [Matrix.mul_assoc] at H ⊢
  linear_combination (1/2:ℂ)*H

def Kdef(N:ℕ):Pol (Fin N) ℂ:=blockFour-alternatingFour

theorem physical_K_value(k n:ℕ)(z:ℝ):
    readAt (funnel k n z false) (funnel k n z true) (Kdef (k+n))=
      ((z:ℂ)⁻¹)^4*((k:ℂ)*((k:ℂ)^2-1)/24):=by
  rw [Kdef,map_sub,blockFour,alternatingFour,
    physical_mps k n z [false,false,true,true] (by simp),
    physical_mps k n z [false,true,false,true] (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [←mul_sub,true_K_MPS]
  ring

def KNormSquare(N:ℕ):ℝ:=3*(N:ℝ)^2*((N:ℝ)^2-1)

theorem measured_K_norm(N:ℕ):Gaussian.inner (Kdef N) (Kdef N)=(KNormSquare N:ℂ):=by
  unfold Kdef
  rw [←gaussian_rename_isometry (Quarter.embed N),map_sub]
  have A:rename (Quarter.embed N) (blockFour:Pol (Fin N) ℂ)=Quarter.basis N 2:=Quarter.trace_is_wiring N 2
  have B:rename (Quarter.embed N) (alternatingFour:Pol (Fin N) ℂ)=Quarter.basis N 3:=Quarter.trace_is_wiring N 3
  rw [A,B]
  have W:Quarter.wiredK N=Quarter.basis N 2-Quarter.basis N 3:=by
    simp [Quarter.wiredK,Quarter.wiredPacket,Quarter.kC,Fin.sum_univ_succ];ring
  rw [←W,Quarter.wired_K_norm]
  unfold KNormSquare
  push_cast
  ring

theorem positive_K_norm(N:ℕ)(h:2≤N):0<KNormSquare N:=by
  unfold KNormSquare
  have E:(2:ℝ)≤N:=by exact_mod_cast h
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg ((N:ℝ)-2)])

/-- κ is the coefficient of each physical free complex
scalar propagator. Four fields give κ^4 times the
independently measured unit-covariance Gram. -/
def normalizedK(N:ℕ)(κ:ℝ):Pol (Fin N) ℂ:=
  C ((1/(κ^2*Real.sqrt (KNormSquare N)):ℝ):ℂ)*Kdef N

theorem normalized_K_gram(N:ℕ)(hN:2≤N)(κ:ℝ)(hκ:0<κ):
    (κ:ℂ)^4*Gaussian.inner (normalizedK N κ) (normalizedK N κ)=1:=by
  unfold normalizedK
  rw [PPWave.gram_scalar_right,←inner_conj,PPWave.gram_scalar_right,map_mul,inner_conj,measured_K_norm]
  have H:((Real.sqrt (KNormSquare N):ℝ):ℂ)^2=(KNormSquare N:ℂ):=by
    exact_mod_cast Real.sq_sqrt (positive_K_norm N hN).le
  have S:(Real.sqrt (KNormSquare N):ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.mpr (positive_K_norm N hN)).ne'
  have K:(κ:ℂ)≠0:=by exact_mod_cast hκ.ne'
  have W:(KNormSquare N:ℂ)≠0:=by exact_mod_cast (positive_K_norm N hN).ne'
  simp only [Complex.conj_ofReal]
  push_cast
  field_simp [K,S,W]
  rw [H]

theorem actual_normalized_onepoint(k n:ℕ)(h:2≤k+n)(z κ:ℝ)(hz:z≠0)(hκ:0<κ):
    readAt (funnel k n z false) (funnel k n z true) (normalizedK (k+n) κ)=
      (k:ℂ)*((k:ℂ)^2-1)/(24*(z:ℂ)^4*(κ:ℂ)^2*(Real.sqrt (KNormSquare (k+n)):ℂ)):=by
  unfold normalizedK
  rw [map_mul,show readAt (funnel k n z false) (funnel k n z true)
      (C ((1/(κ^2*Real.sqrt (KNormSquare (k+n))):ℝ):ℂ))=
      ((1/(κ^2*Real.sqrt (KNormSquare (k+n))):ℝ):ℂ) by simp [readAt],
    physical_K_value]
  push_cast
  field_simp [show (z:ℂ)≠0 by exact_mod_cast hz,show (κ:ℂ)≠0 by exact_mod_cast hκ.ne',
    show (Real.sqrt (KNormSquare (k+n)):ℂ)≠0 by
      exact_mod_cast (Real.sqrt_pos.mpr (positive_K_norm (k+n) h)).ne'] <;>ring

#print axioms true_K_MPS
#print axioms physical_K_value
#print axioms normalized_K_gram
#print axioms actual_normalized_onepoint
end AdS5CFT4.Perturbative.DefectMPS
