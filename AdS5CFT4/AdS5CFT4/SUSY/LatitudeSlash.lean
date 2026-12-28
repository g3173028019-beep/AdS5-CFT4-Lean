import AdS5CFT4.SUSY.LatitudeClifford
/-! Actual 5 selected Clifford pullback directions for the loop.
The odd spinor variation determines the full loop when cos θ
is nonzero, by the literal nullness of the combined gauge/scalar
coupling, not by assuming Fourier relations independently. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def slash(w:Fin 5→ℂ):M32:=∑i,w i • lg i
lemma slash_mul(u v:Fin 5→ℂ):slash u*slash v=
 ∑i,∑j,(u i*v j) • (lg i*lg j):=by
 unfold slash
 rw [Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i hi
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 rw [smul_mul_assoc,mul_smul_comm,smul_smul]
theorem slash_cliff(u v:Fin 5→ℂ):
 slash u*slash v+slash v*slash u=(2*(∑i,u i*v i)) • (1:M32):=by
 rw [slash_mul,slash_mul,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j=>(v i*u j) • (lg i*lg j))]
 rw [←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib]
 have E(i j:Fin 5):(u i*v j) • (lg i*lg j)+(v j*u i) • (lg j*lg i)=
   (u i*v j) • (lg i*lg j+lg j*lg i):=by rw [mul_comm (v j),smul_add]
 simp_rw [E,lg_cliff,smul_ite,smul_zero,smul_smul]
 simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [←Finset.sum_smul]
 congr 1
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 ring
lemma slash_square(w:Fin 5→ℂ):slash w*slash w=(∑i,w i*w i) • (1:M32):=by
 have E:=slash_cliff w w
 ext a b
 have F:=congrArg (fun X:M32=>X a b) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at F ⊢
 linear_combination F/2

def X(a b:ℝ):M32:=(a:ℂ) • P+(b:ℂ) • Q
def D0(s:ℝ):M32:=Complex.I • Q+(s:ℂ) • A
def D1(s:ℝ):M32:=(-Complex.I) • P+(s:ℂ) • B
def D(s a b:ℝ):M32:=(a:ℂ) • D0 s+(b:ℂ) • D1 s

def dCoe(s a b:ℝ):Fin 5→ℂ:=![(-Complex.I)*(b:ℂ),Complex.I*(a:ℂ),(s:ℂ)*(a:ℂ),(s:ℂ)*(b:ℂ),0]
lemma D_slash(s a b:ℝ):D s a b=slash (dCoe s a b):=by
 unfold D D0 D1 slash dCoe
 rw [Fin.sum_univ_succ]
 simp [Fin.sum_univ_succ,smul_add,smul_smul,mul_comm,mul_left_comm]
 have F(r:ℝ)(g:M32):(s*r:ℝ) • g=((s:ℂ)*(r:ℂ)) • g:=by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  change ((s*r:ℝ):ℂ) • g=_
  rw [Complex.ofReal_mul]
 rw [F a A,F b B]
 ac_rfl
lemma C_slash:C=slash (fun i=>if i=4 then 1 else 0):=by
 unfold slash
 simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem D_anticomm_C(s a b:ℝ):D s a b*C= -(C*D s a b):=by
 have E:=slash_cliff (dCoe s a b) (fun i=>if i=4 then 1 else 0)
 rw [←D_slash,←C_slash] at E
 simp [mul_ite,dCoe] at E
 exact eq_neg_of_add_eq_zero_left E

theorem D_sq(s c a b:ℝ)(h:s^2+c^2=1)(hu:a^2+b^2=1):
 D s a b*D s a b= -((c:ℂ)^2) • (1:M32):=by
 rw [D_slash,slash_square]
 have H:∑i,dCoe s a b i*dCoe s a b i=-((c:ℂ)^2):=by
  simp [dCoe,Fin.sum_univ_succ]
  have hC:((s:ℂ)^2+(c:ℂ)^2)=1:=by exact_mod_cast h
  have huC:((a:ℂ)^2+(b:ℂ)^2)=1:=by exact_mod_cast hu
  calc
   _=Complex.I^2*((a:ℂ)^2+(b:ℂ)^2)+(s:ℂ)^2*((a:ℂ)^2+(b:ℂ)^2):=by ring
   _=_:=by rw [pow_two Complex.I,Complex.I_mul_I,huC,mul_one,mul_one];linear_combination hC
 rw [H]
#print axioms slash_cliff
#print axioms D_anticomm_C
#print axioms D_sq
end AdS5CFT4.SUSY.IIBSpin.Latitude
