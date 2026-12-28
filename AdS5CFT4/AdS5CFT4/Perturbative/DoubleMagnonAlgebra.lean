import AdS5CFT4.Perturbative.GiantMagnonGeometry

/-! # Polynomial equations for the head-on two–giant-magnon string

Specialize the Spradlin–Volovich two-HM solution (hep-th/0607009, §5.3)
to opposite velocities ±v with s²+v²=1. Use normalized coordinates
U=σ/s,T=t/s, abbreviating (x,y)=(sinh U,cosh U),
(m,h)=(sinh(vT),cosh(vT)). The co-rotating numerator N of the
embedding has denominator D=v² y²+m² which never vanishes. All
relations below are cross-multiplied polynomial certificates, independent
of taking limits in time or importing sine–Gordon dynamics. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open scoped BigOperators
open Real
set_option linter.unusedSimpArgs false
abbrev Vec:=Fin 3→ℝ
def dot (a b : Vec) := a 0*b 0+a 1*b 1+a 2*b 2
def D (v y m : ℝ) := v^2*y^2+m^2
def Dt (v m h : ℝ) :=2*v*m*h
def Dx (v x y : ℝ) :=2*v^2*x*y
def Dtt (v m h : ℝ) :=2*v^2*(h^2+m^2)
def Dxx (v x y : ℝ) :=2*v^2*(x^2+y^2)
def N (s v x y m h : ℝ) : Vec:= ![-D v y m+2*s^2*m^2,2*v*s*m*h,-2*v*s*x*m]
def Nt (s v x y m h : ℝ) : Vec:= ![-Dt v m h+4*s^2*v*m*h-s*(N s v x y m h 1),
  2*v^2*s*(h^2+m^2)+s*(N s v x y m h 0),-2*v^2*s*x*h]
def Nx (s v x y m : ℝ) : Vec:= ![-Dx v x y,0,-2*v*s*y*m]
def Ntt (s v x y m h : ℝ) : Vec:= ![-Dtt v m h+4*s^2*v^2*(h^2+m^2)-2*s*(2*v^2*s*(h^2+m^2))-s^2*(N s v x y m h 0),
  8*v^3*s*m*h+2*s*(-Dt v m h+4*s^2*v*m*h)-s^2*N s v x y m h 1,-2*v^3*s*x*m]
def Nxx (s v x y m : ℝ) : Vec:= ![-Dxx v x y,0,-2*v*s*x*m]
def vel (s v x y m h : ℝ) : Vec:= fun i=>Nt s v x y m h i*D v y m-N s v x y m h i*Dt v m h
def space (s v x y m h : ℝ) : Vec:=fun i=>Nx s v x y m i*D v y m-N s v x y m h i*Dx v x y
def stretch (s v y m : ℝ) :=4*s^2*v^2*m^2*y^2
def acceleration (s v x y m h : ℝ) (i : Fin 3) :=
  (Ntt s v x y m h i-Nxx s v x y m i)*D v y m^2
  -2*(Nt s v x y m h i*Dt v m h-Nx s v x y m i*Dx v x y)*D v y m
  -N s v x y m h i*(Dtt v m h-Dxx v x y)*D v y m
  +2*N s v x y m h i*((Dt v m h)^2-(Dx v x y)^2)

theorem norm_poly {s v x y m h : ℝ} (V : s^2+v^2=1) (X : y^2-x^2=1) (M : h^2-m^2=1) :
    dot (N s v x y m h) (N s v x y m h)=D v y m^2:=by
  simp [dot,N,D];grobner

theorem space_poly {s v x y m h : ℝ} (V : s^2+v^2=1) (X : y^2-x^2=1) (M : h^2-m^2=1) :
    dot (space s v x y m h) (space s v x y m h)=stretch s v y m*D v y m^2:=by
  simp [dot,space,stretch,N,Nx,D,Dx];grobner

theorem time_poly {s v x y m h : ℝ} (V : s^2+v^2=1) (X : y^2-x^2=1) (M : h^2-m^2=1) :
    dot (vel s v x y m h) (vel s v x y m h)=s^2*D v y m^4-stretch s v y m*D v y m^2:=by
  simp [dot,vel,stretch,N,Nt,D,Dt];grobner

theorem cross_poly {s v x y m h : ℝ} (V : s^2+v^2=1) (X : y^2-x^2=1) (M : h^2-m^2=1) :
    dot (vel s v x y m h) (space s v x y m h)=0:=by
  simp [dot,vel,space,N,Nt,Nx,D,Dt,Dx];grobner

theorem eom_poly {s v x y m h : ℝ} (V : s^2+v^2=1) (X : y^2-x^2=1) (M : h^2-m^2=1) (i : Fin 3) :
    acceleration s v x y m h i= -(s^2*D v y m^2-2*stretch s v y m)*N s v x y m h i:=by
  fin_cases i <;>simp [acceleration,stretch,N,Nt,Nx,Ntt,Nxx,D,Dt,Dx,Dtt,Dxx] <;>grobner

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.eom_poly
