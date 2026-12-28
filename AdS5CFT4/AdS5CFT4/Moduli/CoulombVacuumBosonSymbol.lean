import AdS5CFT4.Moduli.CoulombFermionEuclidean
import AdS5CFT4.Moduli.CoulombGaugeFixedTen
/-! Actual constant diagonal Coulomb background and complex Fourier
extensions of the original ten-label bosonic Feynman-gauge operator
and FP variation. The continuum is four dimensional; internal
derivative slots are zero. Euclidean Fourier momentum is the original
four-covector, including its independently Wick-rotated time entry. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion
open Gauge Matrix Complex Finset LandauW CoulombBlock
open scoped BigOperators

def smoothVacuum{N:ℕ}(x:Positions N):Bosons N Smooth:=
    pack (fun _=>0) (fun I=>diagonal (fun a=>const (-Complex.I*(x a I:ℂ))))

theorem actual_vacuum_derivative{N:ℕ}(x:Positions N)(i j:Label):
    slotD continuum i (smoothVacuum x j)=0:=by
  cases i with
  | inr I=> rfl
  | inl μ=>
    cases j with
    | inl ν=>simp [slotD,smoothVacuum,pack]
    | inr I=>
      apply Matrix.ext;intro a b
      change continuum.partialD μ (diagonal (fun a=>const (-Complex.I*(x a I:ℂ))) a b)=0
      by_cases e:a=b
      · subst b; rw [Matrix.diagonal_apply_eq]; exact d_constant _ _
      · simp [Matrix.diagonal_apply_ne _ e]

theorem actual_vacuum_flat{N:ℕ}(x:Positions N)(i j:Label):
    tensor continuum (smoothVacuum x) i j=0:=by
  simp only [tensor,actual_vacuum_derivative,sub_self,zero_add]
  cases i <;>cases j <;>simp [smoothVacuum,pack,Gauge.bracket,Matrix.diagonal_mul_diagonal,mul_comm]

def smoothRootCoeff(p:Space→ℝ)(d:ScalarLabel→ℝ)(i:Label):ℂ:=
    Complex.I*((Sum.elim (ScalarPhoton.lower p) (fun I=> -d I) i:ℝ):ℂ)

def wave{N:ℕ}(p:Space→ℝ)(A:Colour N ℂ):Colour N Smooth:=
    fun a b=>const (A a b)*ScalarPhoton.scalarMode p

theorem actual_internal_root_entry{N:ℕ}(x:Positions N)(I:ScalarLabel)(X:Colour N Smooth)(a b:Fin N):
    coupled continuum (smoothVacuum x) (.inr I) X a b=
      const (-Complex.I*(displacement x a b I:ℂ))*X a b:=by
  simp only [smoothVacuum,coupled_internal]
  simp only [Gauge.bracket,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [mul_comm (X a b),←sub_mul]
  unfold const displacement
  rw [←map_sub]
  congr 2
  push_cast;ring

theorem actual_external_root_entry{N:ℕ}(x:Positions N)(μ:Space)(X:Colour N Smooth)(a b:Fin N):
    coupled continuum (smoothVacuum x) (.inl μ) X a b=continuum.partialD μ (X a b):=by
  change (cov continuum (fun _=>0) μ X) a b=_
  simp [cov,Gauge.bracket,entryD_apply]

theorem actual_wave_cov{N:ℕ}(x:Positions N)(p:Space→ℝ)(A:Colour N ℂ)(i:Label):
    coupled continuum (smoothVacuum x) i (wave p A)=
      wave p (fun a b=>smoothRootCoeff p (displacement x a b) i*A a b):=by
  apply Matrix.ext;intro a b
  cases i with
  | inl μ=>
    rw [actual_external_root_entry]
    have J:continuum.partialD μ (ScalarPhoton.scalarMode p)=
        const (Complex.I*(ScalarPhoton.lower p μ:ℂ))*ScalarPhoton.scalarMode p:=
      ScalarPhoton.actual_mode_jet p μ
    simp only [wave,continuum.leibniz,const,d_constant,zero_mul,zero_add,J,
      smoothRootCoeff,Sum.elim_inl,map_mul]
    ring
  | inr I=>
    rw [actual_internal_root_entry]
    simp only [wave,smoothRootCoeff,Sum.elim_inr,Complex.ofReal_neg,const,map_mul,map_neg]
    ring

theorem actual_wave_box{N:ℕ}(x:Positions N)(p:Space→ℝ)(A:Colour N ℂ)(i:Label):
    actualBox continuum (smoothVacuum x) i (wave p A)=
      wave p (fun a b=>(smoothRootCoeff p (displacement x a b) i)^2*A a b):=by
  unfold actualBox
  rw [actual_wave_cov x p A i,actual_wave_cov x p (fun a b=>smoothRootCoeff p (displacement x a b) i*A a b) i]
  congr 1
  ext a b
  ring

theorem root_coeff_square_sum(p:Space→ℝ)(d:ScalarLabel→ℝ):
    (∑i:Label,(smoothRootCoeff p d i)^2)= -(Eenergy p d:ℂ):=by
  unfold smoothRootCoeff Eenergy massSq ScalarPhoton.lower
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,Complex.ofReal_mul]
  push_cast
  -- both the four lowered real momenta and six signed positions have
  -- unchanged Euclidean squares.
  have H(μ:Space):(Complex.I*((ScalarPhoton.eta μ:ℝ):ℂ)*(p μ:ℂ))^2= -(p μ:ℂ)^2:=by
    unfold ScalarPhoton.eta
    split_ifs <;>push_cast <;>ring_nf <;>rw [Complex.I_sq] <;>ring
  have J(I:ScalarLabel):(Complex.I*(-(d I:ℂ)))^2= -(d I:ℂ)^2:=by
    ring_nf;rw [Complex.I_sq];ring
  simp only [←mul_assoc,H,J,Finset.sum_neg_distrib]
  ring

theorem actual_scalar_Eoperator{N:ℕ}(x:Positions N)(p:Space→ℝ)(A:Colour N ℂ)(a b:Fin N):
    (-(∑i:Label,actualBox continuum (smoothVacuum x) i (wave p A))) a b=
      const (Eenergy p (displacement x a b):ℂ)*wave p A a b:=by
  simp only [actual_wave_box,Matrix.neg_apply,Matrix.sum_apply,wave]
  unfold const
  simp only [map_mul,←Finset.sum_mul,←map_sum,root_coeff_square_sum,map_neg]
  ring

theorem actual_ghost_symbol{N:ℕ}(x:Positions N)(p:Space→ℝ)(A:Colour N ℂ)(a b:Fin N):
    (- fixDiv continuum (smoothVacuum x) (fun i=>coupled continuum (smoothVacuum x) i (wave p A))) a b=
      const (Eenergy p (displacement x a b):ℂ)*wave p A a b:=by
  rw [ghost_operator]
  exact actual_scalar_Eoperator x p A a b

theorem actual_vector_symbol{N:ℕ}(x:Positions N)(p:Space→ℝ)(A:Label→Colour N ℂ)(j:Label)(a b:Fin N):
    (- vectorEnd continuum (smoothVacuum x) (fun i=>wave p (A i)) j) a b=
      const (Eenergy p (displacement x a b):ℂ)*wave p (A j) a b:=by
  unfold vectorEnd
  simp only [actual_vacuum_flat,Gauge.bracket,Matrix.zero_mul,Matrix.mul_zero,sub_self,smul_zero,sub_zero]
  exact actual_scalar_Eoperator x p (A j) a b

#print axioms actual_vacuum_flat
#print axioms actual_wave_cov
#print axioms actual_ghost_symbol
#print axioms actual_vector_symbol
end AdS5CFT4.Moduli.CoulombFermion
