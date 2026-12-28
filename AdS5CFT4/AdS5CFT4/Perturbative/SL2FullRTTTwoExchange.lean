import AdS5CFT4.Perturbative.SL2FullRTTVacuum

/-! True two-creator off-shell exchange from the measured RTT components.
The same physical row appears in both wanted and unwanted terms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Complex
def fw (η u v:ℂ):ℂ:=1+η/(u-v)
def gw (η u v:ℂ):ℂ:= -η/(u-v)

private theorem solve_D {B:Type*}[AddCommGroup B][Module ℂ B](u v:ℂ)
    (h:u≠v)(a b c:B)(E:(v-u) • (b-a)=I • (c-b)):
      a=fw (-I) u v • b+gw (-I) u v • c:=by
  have N:v-u≠0:=sub_ne_zero.mpr h.symm
  have V:=congrArg (fun z:B=>(v-u)⁻¹ • z) E
  simp only [smul_smul,inv_mul_cancel₀ N,one_smul] at V
  have Q:(v-u)⁻¹*I= -I/(u-v):=by
    rw [show v-u=-(u-v) by ring,inv_neg,div_eq_mul_inv];ring
  rw [Q,smul_sub] at V
  unfold fw gw
  rw [add_smul,one_smul,neg_neg]
  calc
    a=b-(b-a):=by abel
    _=_:=by rw [V,neg_div,neg_smul,neg_smul];abel

theorem actual_D_C_offshell {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℂ)(h:u≠v):
    Drow s u*Crow s v=fw (-I) u v • (Crow s v*Drow s u)+
      gw (-I) u v • (Crow s u*Drow s v):=
  solve_D u v h _ _ _ (mono_component s hs v u 1 0 1 1)

theorem actual_A_C_fw {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℂ)(h:u≠v):
    Arow s u*Crow s v=fw I u v • (Crow s v*Arow s u)+
      gw I u v • (Crow s u*Arow s v):=by
  rw [actual_A_C_offshell s hs u v h,fw,gw]
  rw [neg_div,sub_eq_add_neg]
  exact congrArg (fun z:Op n=>(1+I/(u-v)) • (Crow s v*Arow s u)+z)
    ((neg_smul (I/(u-v)) (Crow s u*Arow s v)).symm)

theorem exchange_scalar (η u v w:ℂ)(uv:u≠v)(uw:u≠w)(vw:v≠w):
    fw η u v*gw η u w+gw η u v*gw η v w=gw η u w*fw η w v:=by
  unfold fw gw
  field_simp [sub_ne_zero.mpr uv,sub_ne_zero.mpr uw,sub_ne_zero.mpr vw,sub_ne_zero.mpr vw.symm]
  <;> ring

theorem two_exchange {B:Type*}[Ring B][Algebra ℂ B](C T:ℂ→B)(η u v w:ℂ)
    (uv:u≠v)(uw:u≠w)(vw:v≠w)(H:∀x y,x≠y→
      T x*C y=fw η x y • (C y*T x)+gw η x y • (C x*T y))
    (cv:Commute (C v) (C u)):
    T u*C v*C w=
      (fw η u v*fw η u w) • (C v*C w*T u)+
      (gw η u v*fw η v w) • (C u*C w*T v)+
      (gw η u w*fw η w v) • (C u*C v*T w):=by
  rw [H u v uv,add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc,mul_assoc,
    H u w uw,H v w vw]
  simp only [mul_add,mul_smul_comm,smul_add,smul_smul]
  simp only [←mul_assoc]
  rw [cv.eq]
  rw [←exchange_scalar η u v w uv uw vw,add_smul]
  abel

#print axioms actual_D_C_offshell
#print axioms two_exchange
end AdS5CFT4.Perturbative.SL2.FullRTT
