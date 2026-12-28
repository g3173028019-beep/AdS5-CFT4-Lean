import AdS5CFT4.Localization.InstantonRectangleGaussian
/-! # Every positive charge sector, conditional on the rectangle enumeration
The finite divisor sum uses all ordered positive (p,q) with
pq=k, including p=q once. Differentiate the actual summed
Gaussian mass coefficients and the actual Fourier phase, not
merely a formal list of rational amplitudes.
-/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.InstantonRectangle
def pairs(k:ℕ):Finset (ℕ×ℕ):=((Icc 1 k).product (Icc 1 k)).filter (fun a↦a.1*a.2=k)
theorem pair_mem{k:ℕ}{a:ℕ×ℕ}(H:a∈pairs k):0 < a.1 ∧ 0 < a.2 ∧ a.1*a.2=k:=by
  have A:=mem_filter.mp H
  have B:=mem_product.mp A.1
  exact ⟨(mem_Icc.mp B.1).1,(mem_Icc.mp B.2).1,A.2⟩
theorem all_pairs{k:ℕ}(a:ℕ×ℕ)(P:0 < a.1)(Q:0 < a.2)(K0:a.1*a.2=k):a∈pairs k:=by
  unfold pairs
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨P,?_⟩,mem_Icc.mpr ⟨Q,?_⟩⟩,K0⟩
  · rw [←K0];exact Nat.le_mul_of_pos_right _ Q
  · rw [←K0];exact Nat.le_mul_of_pos_left _ P

def sector(k:ℕ)(y:ℝ):ℝ:=∑a∈pairs k,measured a.1 a.2 y
def sector1(k:ℕ)(y:ℝ):ℝ:=∑a∈pairs k,measured1 a.1 a.2 y
def sector2(k:ℕ)(y:ℝ):ℝ:=∑a∈pairs k,measured2 a.1 a.2 y
def sectorAmplitude(k:ℕ)(y:ℝ):ℝ:=∑a∈pairs k,amplitude a.1 a.2 y
def sectorWave(k:ℕ)(y θ:ℝ):ℝ:=exp (-2*k*y)*cos (k*θ)*sector k y

theorem sector_read(k:ℕ)(y θ:ℝ):sectorWave k y θ=∑a∈pairs k,mode a.1 a.2 y θ:=by
  unfold sectorWave sector
  rw [mul_sum]
  apply sum_congr rfl
  intro a H
  have E:K (a.1:ℝ) (a.2:ℝ)=k:=by unfold K;exact_mod_cast (pair_mem H).2.2
  unfold mode
  rw [E]
theorem sector_d0(k:ℕ){y:ℝ}(Y:0 < y):HasDerivAt (sector k) (sector1 k y) y:=
  HasDerivAt.fun_sum (u:=pairs k) (fun a _↦measured_d0 a.1 a.2 Y)
theorem sector_d1(k:ℕ){y:ℝ}(Y:0 < y):HasDerivAt (sector1 k) (sector2 k y) y:=
  HasDerivAt.fun_sum (u:=pairs k) (fun a _↦measured_d1 a.1 a.2 Y)
theorem sector_amplitude_eq(k:ℕ)(y:ℝ):
    sectorAmplitude k y=y^2/4*(sector2 k y-4*k*sector1 k y):=by
  unfold sectorAmplitude sector2 sector1 amplitude
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro a H
  have E:K (a.1:ℝ) (a.2:ℝ)=k:=by unfold K;exact_mod_cast (pair_mem H).2.2
  rw [E]

theorem actual_sector_laplacian(k:ℕ){y:ℝ}(Y:0 < y)(θ:ℝ):
    y^2/4*(deriv (deriv (fun t↦sectorWave k t θ)) y+4*deriv (deriv (sectorWave k y)) θ)=
      exp (-2*k*y)*cos (k*θ)*sectorAmplitude k y:=by
  let K0:ℝ:=k
  have E(t:ℝ):HasDerivAt (fun u:ℝ↦exp (-2*K0*u)) (-2*K0*exp (-2*K0*t)) t:=by
    convert (((hasDerivAt_id' t).const_mul (-2*K0)).exp) using 1;ring
  have D(t:ℝ)(T:0 < t):HasDerivAt (fun u↦sectorWave k u θ)
      ((-2*K0*exp (-2*K0*t)*cos (K0*θ))*sector k t+
        (exp (-2*K0*t)*cos (K0*θ))*sector1 k t) t:=
    ((E t).mul_const (cos (K0*θ))).fun_mul (sector_d0 k T)
  have J:deriv (fun t↦sectorWave k t θ)=ᶠ[𝓝 y] (fun t↦exp (-2*K0*t)*cos (K0*θ)*
    (sector1 k t-2*K0*sector k t)):=by
    filter_upwards [lt_mem_nhds Y] with t T
    exact (D t T).deriv.trans (by ring)
  have dt:=((E y).mul_const (cos (K0*θ))).fun_mul ((sector_d1 k Y).sub ((sector_d0 k Y).const_mul (2*K0)))
  have c1(t:ℝ):HasDerivAt (sectorWave k y) (-K0*sin (K0*t)*exp (-2*K0*y)*sector k y) t:=by
    have C:= (Real.hasDerivAt_cos (K0*t)).comp t ((hasDerivAt_id' t).const_mul K0)
    convert ((C.const_mul (exp (-2*K0*y))).mul_const (sector k y)) using 1
    · funext u;rfl
    · ring
  have c2:HasDerivAt (fun t↦ -K0*sin (K0*t)*exp (-2*K0*y)*sector k y)
      (-K0^2*cos (K0*θ)*exp (-2*K0*y)*sector k y) θ:=by
    have C:= (Real.hasDerivAt_sin (K0*θ)).comp θ ((hasDerivAt_id' θ).const_mul K0)
    convert ((C.const_mul (-K0)).mul_const (exp (-2*K0*y))).mul_const (sector k y) using 1
    · funext u;rfl
    · ring
  have JC:deriv (sectorWave k y)=(fun t↦ -K0*sin (K0*t)*exp (-2*K0*y)*sector k y):=
    funext (fun t↦(c1 t).deriv)
  rw [J.deriv_eq,JC]
  change y^2/4*(deriv _ y+4*deriv _ θ)=_
  erw [dt.deriv,c2.deriv]
  simp only [Pi.sub_apply,Pi.mul_apply]
  rw [sector_amplitude_eq]
  unfold K0
  ring
#print axioms all_pairs
#print axioms sector_read
#print axioms actual_sector_laplacian
end AdS5CFT4.Localization.InstantonRectangle
