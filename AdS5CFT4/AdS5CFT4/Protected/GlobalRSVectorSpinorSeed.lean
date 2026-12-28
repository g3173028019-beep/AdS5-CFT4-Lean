import AdS5CFT4.Gauge.GlobalDiracGround
noncomputable section
namespace AdS5CFT4.Protected.GlobalRS
open Matrix Complex Finset Real
open AdS5CFT4.SUSY AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Gauge.GlobalDirac
open AdS5CFT4.Gauge.GlobalDirac.Regular
open AdS4CFT3.OneLoop.Frame (eps)
open scoped BigOperators
def seed:Fin 3→TwoVector:=![unitSpin,Complex.I • unitSpin,0]
def DY(i a:Fin 3):TwoVector:= -(∑j:Fin 3,(eps i a j:ℂ) • seed j)
theorem seed_nonzero:seed 0 0=1:=by norm_num [seed,unitSpin]
/-- Literal tensor-spinor gamma trace in the original unit S³ frame. -/
theorem angular_trace: (∑a:Fin 3,sig a *ᵥ seed a)=0:=by
 ext c;fin_cases c <;>norm_num [seed,unitSpin,sig,pauli,Matrix.mulVec,dotProduct,Finset.sum_apply,Fin.sum_univ_three,Fin.sum_univ_two,smul_eq_mul] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
/-- The actual covector Γ has minus omega^c_a; the spin connection
for constant components is separately −iσ/2, not zero. -/
theorem angular_connection(A AD BD:ℝ)(i a j:Fin 3):omega A AD BD (angularIndex i) (angularIndex j) (angularIndex a)=eps i a j:=by
 fin_cases i <;>fin_cases a <;>fin_cases j <;>norm_num [omega,omegaRadial,omegaAngular,angularIndex,ae,eps]
theorem actual_DY(A AD BD:ℝ)(i a:Fin 3):
 -(∑j:Fin 3,(omega A AD BD (angularIndex i) (angularIndex j) (angularIndex a):ℂ) • seed j)=DY i a:=by
 simp only [angular_connection,DY]
theorem angular_divergence:(∑a:Fin 3,(DY a a+sphereSpin a *ᵥ seed a))=0:=by
 ext c;fin_cases c <;>simp_rw [actual_constant_spin] <;>
 norm_num [DY,seed,unitSpin,eps,sig,pauli,Matrix.mulVec,dotProduct,Finset.sum_apply,Fin.sum_univ_three,Fin.sum_univ_two,smul_eq_mul] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
theorem actual_vector_spinor_eigen(a:Fin 3):sphereDirac (seed a) (fun i=>DY i a)=(-I*(5/2:ℂ)) • seed a:=by
 unfold sphereDirac
 simp_rw [actual_constant_spin]
 fin_cases a <;>ext c <;>fin_cases c <;>
 norm_num [DY,seed,unitSpin,eps,sig,pauli,Matrix.mulVec,dotProduct,Finset.sum_apply,Fin.sum_univ_three,Fin.sum_univ_two,smul_eq_mul] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
/-- External angular field rows with the same radial spinor amplitudes. -/
def spinRows(f g:ℂ)(a:Fin 3):FourVector:=spinPair f g (seed a)
theorem trace4(f g:ℂ):(∑a:Fin 3,gAngle a *ᵥ spinRows f g a)=0:=by
 simp_rw [spinRows,gAngle_pair]
 have H(i:Two):(∑a:Fin 3,sig a *ᵥ seed a) i=0:=by rw [angular_trace];rfl
 ext i;rcases i with i|i <;>simp only [spinPair,Finset.sum_apply,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
 all_goals rw [←Finset.mul_sum];simp [←Finset.sum_apply,H]
/-- Original 5d warp connection into the radial covector slot. -/
lemma radial_connection(A AD BD:ℝ)(i j:Fin 3):omega A AD BD (angularIndex i) (angularIndex j) 0=if i=j then BD/A else 0:=by
 fin_cases i <;>fin_cases j <;>norm_num [omega,omegaRadial,omegaAngular,angularIndex,ae,AdS5CFT4.Gauge.RNDirac.eta,scale]
lemma time_connection(A AD BD:ℝ)(i j:Fin 3):omega A AD BD (angularIndex i) (angularIndex j) 4=0:=by
 fin_cases i <;>fin_cases j <;>norm_num [omega,omegaRadial,omegaAngular,angularIndex,ae]
theorem zero_external_radial_row(A AD BD:ℝ)(f g:ℂ):
 (∑i:Fin 3,gAngle i *ᵥ (-(∑j:Fin 3,(omega A AD BD (angularIndex i) (angularIndex j) 0:ℂ) • spinRows f g j)))=0:=by
 have T(i:Fin 3):-(∑j:Fin 3,(omega A AD BD (angularIndex i) (angularIndex j) 0:ℂ) • spinRows f g j)=(-(BD/A:ℝ):ℂ) • spinRows f g i:=by
   rw [Finset.sum_eq_single i]
   · simp [radial_connection,neg_smul]
   · intro j _ h;simp [radial_connection,Ne.symm h]
   · simp
 simp_rw [T,Matrix.mulVec_smul,←smul_sum,trace4,smul_zero]
/-- True original spinor Dirac contraction in each physical angular
covector row, with the actual added vector connection DY (not a
spin-1/2 angular scalar approximation). mL=3/2 also the massless RS branch. -/
theorem actual_selected_angular_rows{L ρ:ℝ}(lp:0<L)(sp:0<Real.sin ρ)(cp:0<Real.cos ρ)(n:ℕ)(a:Fin 3):
 actualDirac (A L ρ) (B L ρ) (AD L ρ) (BD L ρ) (massDimensionless/L)
  (physicalPsi L false 1 n (seed a) 0 ρ)
  (fieldJet L ρ (frequency false 1 n) (originalMode false 1 n ρ).1 (originalMode false 1 n ρ).2 (deriv (originalMode false 1 n) ρ).1 (deriv (originalMode false 1 n) ρ).2 (seed a) (fun i=>DY i a))=0:=by
 apply actual_IIB_selected_Dirac lp sp cp false 1 n (seed a) (fun i=>DY i a)
 rw [actual_vector_spinor_eigen]; norm_num [kappa]
theorem selected_frequency(n:ℕ):frequency false 1 n=9/2+2*n:=by rw [actual_energy];norm_num <;>ring
#print axioms angular_trace
#print axioms angular_divergence
#print axioms actual_vector_spinor_eigen
#print axioms zero_external_radial_row
#print axioms actual_selected_angular_rows
#print axioms selected_frequency
end AdS5CFT4.Protected.GlobalRS
