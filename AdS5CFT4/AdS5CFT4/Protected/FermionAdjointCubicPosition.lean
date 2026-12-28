import AdS5CFT4.Protected.FermionAdjointCenter
import AdS5CFT4.Protected.GauginoWeylTransfer
/-! The original finite-colour cubic fermion state read with the true
separated four-dimensional Weyl propagator. This fixes the selected
highest-spin component power and normalization of the free local
operator. No anomalous dimension at nonzero coupling is claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset Complex Real
open scoped Classical BigOperators

def threeMode {d:ℕ}(a b c:Mode d):F d:=create a (pair b c)
lemma threeMode_read {d:ℕ}(a b c:Mode d):
 create a (create b (create c 1))=threeMode a b c:=rfl

lemma third_pair_general {d:ℕ}(p q r x y z:Mode d):
 remove r (remove q (remove p (threeMode x y z)))=
 (kr p x*(kr q y*kr r z-kr q z*kr r y)
 -kr p y*(kr q x*kr r z-kr q z*kr r x)
 +kr p z*(kr q x*kr r y-kr q y*kr r x)) • (1:F d):=by
 unfold threeMode
 simp only [remove_triple,map_add,map_sub,map_smul,pairWick,smul_smul,←add_smul,←sub_smul]

def spinColor {N:ℕ}(p:Color N)(s:Bool):Mode (N*N):=(finProdFinEquiv p,0,s)
lemma spinColor_read {N:ℕ}(p:Color N)(s:Bool):
 spinColor p s=(finProdFinEquiv p,0,s):=rfl
lemma spinKr {N:ℕ}(p q:Color N)(s:Bool):kr (colorMode p) (spinColor q s)=kr p q*kr false s:=by
 unfold colorMode spinColor
 rw [mode_kr]
 simp [kr,finProdFinEquiv.injective.eq_iff]

/-- Each actual crossed spin contraction is the original free Weyl
transfer. The color determinant therefore factors a cubic of a
single propagator component. -/
def transferTriple {N:ℕ}(M:SpinTransfer)(p q r:Color N):Fock N:=
 spinCreate M (finProdFinEquiv p) 0 false
   (spinCreate M (finProdFinEquiv q) 0 false (spinCreate M (finProdFinEquiv r) 0 false 1))

lemma read_spin_modes {N:ℕ}(p q r x y z:Color N)(a b c:Bool):
 tripleBra p q r (threeMode (spinColor x a) (spinColor y b) (spinColor z c))=
 (kr false a*kr false b*kr false c*determinant3 p q r x y z) • (1:Fock N):=by
 unfold tripleBra determinant3
 simp only [LinearMap.comp_apply,third_pair_general,spinKr]
 congr 1
 ring

theorem actual_transferred_triple {N:ℕ}(M:SpinTransfer)(p q r x y z:Color N):
 tripleBra p q r (transferTriple M x y z)=
 (M false false^3*determinant3 p q r x y z) • (1:Fock N):=by
 unfold transferTriple
 simp only [spin_create_read,create_add,create_smul,smul_add,smul_smul,map_add,map_smul]
 -- the eight genuine spin components have been expanded
 simp only [threeMode_read,←spinColor_read,read_spin_modes,kr,ite_true,ite_false,Bool.false_eq_true,
   one_mul,mul_one,zero_mul,mul_zero,zero_smul,smul_zero,add_zero,zero_add,smul_smul]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 ring

def transferTrace(N:ℕ)(M:SpinTransfer):Fock N:=
 ∑i:Fin N,∑j:Fin N,∑k:Fin N,transferTriple M (i,j) (j,k) (k,i)

theorem separated_cube(N:ℕ)(M:SpinTransfer):
 traceBra N (transferTrace N M)=
 (3*(N:ℂ)*((N:ℂ)^2-1)*M false false^3) • (1:Fock N):=by
 unfold traceBra transferTrace
 simp only [LinearMap.sum_apply,map_sum,actual_transferred_triple]
 simp_rw [←sum_smul]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 simp_rw [←mul_sum]
 -- actual signed colour pairing, unchanged under transfer
 have H:=true_unit_entry_cubic_norm N
 rw [actual_trace_cube_Wick] at H
 have H0:=smul_left_injective ℂ (one_ne_zero:(1:Fock N)≠0) H
 have S:(∑i:Fin N,∑j:Fin N,∑k:Fin N,∑a:Fin N,∑b:Fin N,∑c:Fin N,
      determinant3 (a,b) (b,c) (c,a) (i,j) (j,k) (k,i))=
      3*(N:ℂ)*((N:ℂ)^2-1):=by
   rw [←H0]
   apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _
   apply sum_congr rfl;intro k _
   apply sum_congr rfl;intro a _
   apply sum_congr rfl;intro b _
   apply sum_congr rfl;intro c _
   exact determinant_symmetric _ _ _ _ _ _
 rw [S]
 ring

/-- Actual separated selected physical free field. -/
theorem true_position_two_point(N:ℕ)(x:Fin 4→ℝ):
 traceBra N (transferTrace N (propagator x))=
 (3*(N:ℂ)*((N:ℂ)^2-1)*((x 0:ℂ)+I*(x 3:ℂ))^3/(8*(π:ℂ)^6*(radiusSq x:ℂ)^6)) • (1:Fock N):=by
 rw [separated_cube]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 unfold propagator numer
 rw [div_pow]
 ring

lemma radius_scale(x:Fin 4→ℝ)(h:ℝ):
 radiusSq (fun i=>h*x i)=h^2*radiusSq x:=by
 unfold radiusSq
 simp_rw [mul_pow,←mul_sum]

/-- Exact free scale weight 2Δ=9 of the selected local cubic
component at genuinely separated points. -/
theorem actual_scale_dimension(N:ℕ)(x:Fin 4→ℝ)(h:ℝ)(hp:0<h)(hx:0<radiusSq x):
 (h:ℂ)^9 • traceBra N (transferTrace N (propagator (fun i=>h*x i)))=
 traceBra N (transferTrace N (propagator x)):=by
 rw [true_position_two_point,true_position_two_point,smul_smul]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 rw [radius_scale]
 push_cast
 have H:(h:ℂ)≠0:=by exact_mod_cast hp.ne'
 have R:(radiusSq x:ℂ)≠0:=by exact_mod_cast hx.ne'
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 field_simp [H,R,P]

#print axioms actual_scale_dimension
#print axioms actual_transferred_triple
#print axioms separated_cube
#print axioms true_position_two_point
end AdS5CFT4.Protected.FermionTrace
