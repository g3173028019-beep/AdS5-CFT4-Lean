import AdS5CFT4.Protected.TauDiskCurvature
/-! Actual nonlinear Cayley-coordinate wave-map term of the
two-derivative IIB axiodilaton sigma model, on a fixed external
spacetime metric. The target connection is the previously
verified connection of the scalar kinetic metric. The ordinary
wave-map Euler form ∇μ∂^μ X^a + Γ^a_bc ∂X^b·∂X^c is the
coordinate variational formula used here. -/
noncomputable section
namespace AdS5CFT4.Moduli.TauOffMode
open AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Tau.Disk.Geometry
open Complex Finset
open scoped BigOperators ComplexConjugate

def canonicalGradient {n:ℕ}(p q:Jet n)(i:Fin 2):Jet n:=![2 • p,2 • q] i

def targetNonlinear {n:ℕ}(g:Metric n)(w:ℂ)(p q:Jet n)(k:Fin 2):ℝ:=
  ∑i:Fin 2,∑j:Fin 2,christoffel 1 (2*w.re) (2*w.im) k i j*
    contract g (canonicalGradient p q i) (canonicalGradient p q j)

def complexNonlinear {n:ℕ}(g:Metric n)(w:ℂ)(p q:Jet n):ℂ:=
  ((targetNonlinear g w p q 0:ℂ)+Complex.I*(targetNonlinear g w p q 1:ℂ))/2

def gradientBilinear {n:ℕ}(g:Metric n)(p q:Jet n):ℂ:=
  ((contract g p p-contract g q q:ℝ):ℂ)+Complex.I*((2*contract g p q:ℝ):ℂ)

theorem disk_gap_read(w:ℂ):gap (2*w.re) (2*w.im)=1-normSq w:=by
  unfold gap
  rw [normSq_apply]
  ring

theorem actual_target_nonlinearity {n:ℕ}(g:Metric n)(w:ℂ)(h:normSq w<1)(p q:Jet n)
    (hs:∀i j,g i j=g j i):
    complexNonlinear g w p q=2*conj w*gradientBilinear g p q/(1-(normSq w:ℂ)):=by
  have H:(2*w.re)^2+(2*w.im)^2<4:=by rw [normSq_apply] at h;nlinarith
  have d:1-normSq w≠0:=(sub_pos.mpr h).ne'
  unfold complexNonlinear targetNonlinear gradientBilinear
  simp_rw [original_connection 1 _ _ (by norm_num:0<(1:ℝ)) H]
  norm_num [Fin.sum_univ_two,connection,alpha,delta,cell,canonicalGradient,contract_scale]
  rw [disk_gap_read]
  have C:=contract_symm g q p hs
  have D(a:Jet n):a*2=(2:ℝ) • a:=by ext i;simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have E(a b:Jet n):contract g (a*2) (b*2)=4*contract g a b:=by rw [D,D,contract_scale];norm_num
  apply Complex.ext <;>
    simp [Complex.div_re,Complex.div_im,Complex.normSq_apply,E,C] <;>
    field_simp [d] <;> ring_nf <;> simp only [E,C] <;> ring

theorem actual_gradientBilinear {n:ℕ}(g:Metric n)(p q:Jet n)(hs:∀i j,g i j=g j i):
    gradientBilinear g p q=
      ∑i:Fin n,∑j:Fin n,(g i j:ℂ)*((p i:ℂ)+Complex.I*(q i:ℂ))*
        ((p j:ℂ)+Complex.I*(q j:ℂ)):=by
  have C:=contract_symm g q p hs
  apply Complex.ext
  · simp [gradientBilinear,contract,Complex.mul_re,Complex.mul_im,
      Complex.re_sum,Finset.sum_sub_distrib]
  · simp [gradientBilinear,contract,Complex.mul_re,Complex.mul_im,
      Complex.im_sum,Finset.sum_add_distrib]
    have E:(∑i:Fin n,∑j:Fin n,g i j*p i*q j)=contract g p q:=rfl
    have F:(∑i:Fin n,∑j:Fin n,g i j*q i*p j)=contract g q p:=rfl
    rw [show (∑i:Fin n,∑j:Fin n,g i j*p i*q j)=_ from E,F,C]
    ring

#print axioms actual_target_nonlinearity
#print axioms actual_gradientBilinear
end AdS5CFT4.Moduli.TauOffMode
