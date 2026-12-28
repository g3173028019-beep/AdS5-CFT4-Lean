import AdS5CFT4.Gauge.MarginalFGWeylRicci
/-! Actual finite transformed Paneitz quadratic energy on the
normal orthonormal chart. Compute the changed Hessian from the
true transformed connection, raise both curvature indices using
the true inverse, and include the actual determinant density.
No assumption that a finite Weyl transformation leaves the
integrand pointwise invariant. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG.Weyl
open Real Matrix Finset
open AdS5CFT4.Protected.PBH
open scoped BigOperators
def contract(A:M)(p q:Vec):ℝ:=∑i:B,∑j:B,A i j*p i*q j
theorem contract_delta(p q:Vec):contract (fun i j=>delta i j) p q=dot p q:=by
  unfold contract dot
  simp [delta,ite_mul]
theorem trace_cd(u p:Vec):
    (∑i:B,∑k:B,cd u k i i*p k)= -2*dot u p:=by
  unfold cd dot
  simp [delta,Fin.sum_univ_four]
  ring
def covHessW(D:LocalFG)(f:ScalarJet)(x:X)(i j:B):ℝ:=f.hess x i j-
  ∑k:B,wGamma D 1 x k i j*f.grad x k
def lapW(D:LocalFG)(f:ScalarJet)(x:X):ℝ:=∑i:B,∑j:B,wInverse D 1 x i j*covHessW D f x i j
theorem actual_weyl_laplace(D:LocalFG)(f:ScalarJet)(x:X)(hn:Normal D x)(N:g₀ D x=1):
    lapW D f x=exp (-2*D.sigma x)*(tr (f.hess x)+2*dot (Dx D.sigma x) (f.grad x)):=by
  unfold lapW covHessW wInverse
  simp_rw [identity_inv D x N,actual_weyl_connection,normal_gamma D x hn,actual_delta_identity D x N]
  simp only [one_mul,zero_add,mul_one]
  have E:(∑i:B,∑j:B,exp (-2*D.sigma x)*(1:M) i j*
      (f.hess x i j-∑k:B,cd (Dx D.sigma x) k i j*f.grad x k))=
      exp (-2*D.sigma x)*(tr (f.hess x)-(∑i:B,∑k:B,cd (Dx D.sigma x) k i i*f.grad x k)):=by
    unfold tr
    simp [Matrix.one_apply,Fin.sum_univ_four]
    ring
  rw [E,trace_cd]
  ring
theorem actual_weyl_scalar(D:LocalFG)(A:GradRegular D)(S:HessRegular D)(K:GammaRegular D)
    (x:X)(hn:Normal D x)(N:g₀ D x=1):
    wScalar D 1 x=exp (-2*D.sigma x)*tr (shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x)):=by
  unfold wScalar wInverse tr
  simp_rw [identity_inv D x N,actual_finite_Ricci D A S K x hn N]
  simp [Matrix.one_apply,Finset.mul_sum]
def Cphysical(D:LocalFG)(x:X):M:=fun i j=>ricci (wGamma D 1) x i j-
    wScalar D 1 x/3*wMetric D 1 x i j
theorem actual_Cphysical(D:LocalFG)(A:GradRegular D)(S:HessRegular D)(K:GammaRegular D)
    (x:X)(hn:Normal D x)(N:g₀ D x=1):
    Cphysical D x=Ctensor (shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x)):=by
  ext i j
  unfold Cphysical Ctensor wMetric
  rw [actual_finite_Ricci D A S K x hn N,actual_weyl_scalar D A S K x hn N,N]
  have E:exp (-2*D.sigma x)*exp (2*D.sigma x)=1:=by rw [←exp_add,show -2*D.sigma x+2*D.sigma x=0 by ring,exp_zero]
  simp only [mul_one]
  rw [show (1:M) i j=delta i j by simp [Matrix.one_apply,delta]]
  calc _=shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x) i j-
      (tr (shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x))/3*delta i j)*
      (exp (-2*D.sigma x)*exp (2*D.sigma x)):=by ring
    _=_:=by rw [E,mul_one]
theorem actual_weyl_volume(D:LocalFG)(x:X)(N:g₀ D x=1):
    sqrt (wMetric D 1 x).det=exp (4*D.sigma x):=by
  have E:wMetric D 1 x=(exp (2*D.sigma x))•(1:M):=by
    ext i j;simp [wMetric,N]
  rw [E,Matrix.det_smul,Matrix.det_one,mul_one]
  simp only [Fintype.card_fin]
  have F:exp (2*D.sigma x)^4=(exp (4*D.sigma x))^2:=by
    rw [←exp_nat_mul,←exp_nat_mul]
    congr 1
    push_cast;ring
  rw [F,sqrt_sq (exp_pos _).le]
def baseEnergy(Ric Hess:M)(p:Vec):ℝ:=(tr Hess)^2-2*contract (Ctensor Ric) p p
def transformedEnergy(Ric Hf Hw:M)(u p:Vec):ℝ:=
    (tr Hf+2*dot u p)^2-2*contract (Ctensor (shiftedRic Ric Hw u)) p p
def physicalEnergy(D:LocalFG)(f:ScalarJet)(x:X):ℝ:=
    sqrt (wMetric D 1 x).det*(lapW D f x^2-2*
      ∑i:B,∑j:B,∑k:B,∑l:B,
      wInverse D 1 x i k*wInverse D 1 x j l*Cphysical D x i j*f.grad x k*f.grad x l)
theorem actual_physical_transformed_energy(D:LocalFG)(A:GradRegular D)(S:HessRegular D)(K:GammaRegular D)
    (f:ScalarJet)(x:X)(hn:Normal D x)(N:g₀ D x=1):
    physicalEnergy D f x=transformedEnergy (ricci (gamma D) x) (f.hess x) (S.hess x)
      (Dx D.sigma x) (f.grad x):=by
  rw [physicalEnergy,actual_weyl_volume D x N,actual_weyl_laplace D f x hn N,actual_Cphysical D A S K x hn N]
  unfold wInverse transformedEnergy
  rw [identity_inv D x N]
  simp only [mul_one]
  have H:(∑i:B,∑j:B,∑k:B,∑l:B,
      exp (-2*D.sigma x)*(1:M) i k*(exp (-2*D.sigma x)*(1:M) j l)*
      Ctensor (shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x)) i j*f.grad x k*f.grad x l)=
      exp (-2*D.sigma x)^2*contract (Ctensor (shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x))) (f.grad x) (f.grad x):=by
    unfold contract
    simp only [Finset.mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp [Matrix.one_apply];ring
      · intro l _ hl; simp [Matrix.one_apply,Ne.symm hl]
      · simp
    · intro k _ hk; simp [Matrix.one_apply,Ne.symm hk]
    · simp
  rw [H]
  have E:exp (4*D.sigma x)*exp (-2*D.sigma x)^2=1:=by
    rw [←exp_nat_mul,←exp_add,show 4*D.sigma x+(2:ℕ)*(-2*D.sigma x)=0 by ring,exp_zero]
  calc _=(exp (4*D.sigma x)*exp (-2*D.sigma x)^2)*
      ((tr (f.hess x)+2*dot (Dx D.sigma x) (f.grad x))^2-2*
       contract (Ctensor (shiftedRic (ricci (gamma D) x) (S.hess x) (Dx D.sigma x))) (f.grad x) (f.grad x)):=by ring
    _=_:=by rw [E,one_mul]
theorem transformed_difference(Ric Hf Hw:M)(u p:Vec):
    transformedEnergy Ric Hf Hw u p-baseEnergy Ric Hf p=
      4*tr Hf*dot u p+4*contract Hw p p-2*tr Hw*dot p p:=by
  unfold transformedEnergy baseEnergy contract dot tr
  simp_rw [actual_shifted_C]
  simp [delta,tr,Fin.sum_univ_four]
  ring
#print axioms actual_weyl_laplace
#print axioms actual_Cphysical
#print axioms actual_physical_transformed_energy
#print axioms transformed_difference
end AdS5CFT4.Gauge.MarginalFG.Weyl
