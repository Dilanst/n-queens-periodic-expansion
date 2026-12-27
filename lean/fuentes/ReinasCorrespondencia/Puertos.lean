import ReinasCorrespondencia.Grados

/-! Lectura de las aperturas de las redes en sus propios paquetes.
Las variables de las dos entradas etiquetan grados residuales, de modo
que un sitio siempre aporta su 1 antes de que se lea su etiqueta. -/
namespace ReinasCorrespondencia
noncomputable section
open Finset ReinasCoste ReinasExtraccion ReinasRecorte
open scoped Classical
set_option maxHeartbeats 1500000

def elemental : Cadena := ⟨[], fun _ => true⟩

def invierte (c : Cadena) : Cadena :=
  ⟨c.sitios.reverse, fun i => c.usaCampo (longitud c - i)⟩

theorem invierteExtremos (c : Cadena) :
    longitud (invierte c) = longitud c ∧
    (0 ∈ tramos (invierte c) ↔ longitud c ∈ tramos c) ∧
    (longitud (invierte c) ∈ tramos (invierte c) ↔ 0 ∈ tramos c) := by
  simp [tramos, invierte, longitud]

structure Etiquetas {T : Tablero} (X : Campos T) where
  sitio : ∀ F i j, (X.sitio F i j).indice → ℕ
  campo : ∀ x y, (X.campo x y).indice → Cadena

section
variable {T : Tablero} {X : Campos T}
def leePuerto (L : Etiquetas X) (D : Diagrama)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (p : Puerto) : (parAbierto X D pos lam mu p).indice → Cadena := by
  let l := D.lineaP T pos lam mu p
  let r := D.lineaP T pos lam mu (D.par p)
  unfold parAbierto
  cases D.tipo p <;> cases p.esNudo <;> cases (D.par p).esNudo
  · exact fun _ => elemental
  · exact fun _ => elemental
  · exact fun _ => elemental
  · exact fun _ => elemental
  · exact L.campo l r
  · exact L.campo l r
  · exact fun i => invierte (L.campo r l i)
  · exact L.campo l r

def fichasRed (L' : Etiquetas X) : Fichas X := by
  intro d i
  rcases i with ⟨p, l, u, s, a⟩
  exact ⟨fun k => L'.sitio (d.dirs k) (p k).1 (p k).2 (s k),
    fun v => if h : v ∈ d.primeros then leePuerto L' d p l u v (a ⟨v,h⟩)
             else elemental⟩
end

def prolonga (c : Cadena) (h : ℕ) (b : Bool) : Cadena :=
  ⟨c.sitios ++ [h], fun i => if i = longitud c + 1 then b else c.usaCampo i⟩

theorem prolongaCampos (c : Cadena) (h : ℕ) (b : Bool) :
    longitud (prolonga c h b) = longitud c + 1 ∧
    (prolonga c h b).usaCampo (longitud c+1) = b ∧
    ∀ i ≤ longitud c, (prolonga c h b).usaCampo i = c.usaCampo i := by
  refine ⟨by simp [prolonga, longitud], by simp [prolonga], ?_⟩
  intro i hi
  simp only [prolonga, if_neg (by omega : i ≠ longitud c + 1)]

abbrev GradosH (H : MatPaq) := ∀ i j, (H i j).indice → ℕ
abbrev TramosB (B : MatPaq) := ∀ i j, (B i j).indice → Bool

section
variable (S : Finset Linea) {B H : MatPaq}
def leeCamino (β : TramosB B) (δ : GradosH H) :
    ∀ l i j, (camino S B H l i j).indice → Cadena
  | 0,i,j,x => ⟨[], fun _ => β i j x⟩
  | l+1,i,j,x =>
    let k := x.1
    let u := x.2.1.1
    prolonga (leeCamino β δ l i u x.2.1.2.1) (δ u k x.2.1.2.2) (β k j x.2.2)

theorem longitudCamino (β : TramosB B) (δ : GradosH H)
    (l : ℕ) (i j : Linea) (x : (camino S B H l i j).indice) :
    longitud (leeCamino S β δ l i j x) = l := by
  induction l generalizing i j with
  | zero => rfl
  | succ l ih => rw [leeCamino, (prolongaCampos _ _ _).1, ih]

def leeArista (E : MatPaq) (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (i j : Linea) : (arista S E B H L i j).indice → Cadena :=
  fun x => if h : x.1 = 0 then elemental else
    leeCamino S β δ x.1 i j (by
      have y := x.2
      change (if x.1 = 0 then E i j else escalaPaq ((-1:ℂ)^(x.1-1)) (camino S B H x.1 i j)).indice at y
      rw [if_neg h] at y
      exact y)

theorem longitudArista (E : MatPaq) (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (i j : Linea) (x : (arista S E B H L i j).indice) :
    longitud (leeArista S E β δ L i j x) = x.1 := by
  unfold leeArista
  split
  · exact (show longitud elemental = 0 from rfl).trans (by symm; assumption)
  · exact longitudCamino _ _ _ _ _ _ _

end

def tramosTorres (R C : Finset Linea) (s : ℝ) : TramosB (pTorres R C s) :=
  fun _ _ i => decide (i.1 ≠ 0)

def etiquetasFisicas (T : Tablero) (K : ℝ)
    (x : Finset Fam → Fin T.n → Fin T.n → Paquete)
    (S : Finset Linea) (E : MatPaq) {B H : MatPaq}
    (L : ℕ) (β : TramosB B) (δ : GradosH H)
    (dx : ∀ F i j, (x F i j).indice → ℕ) :
    Etiquetas (camposCaminos T K x S E B H L) :=
  ⟨dx, leeArista S E β δ L⟩

/-! Un ciclo de l+1 sitios es el camino B(HB)^l terminado en H.
El último sitio se paga una vez y no crea otro tramo de campo. -/
def traza (S : Finset Linea) (B H : MatPaq) (l : ℕ) : Paquete :=
  escalaPaq ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1)))
    (unePaq S fun i => caminoProd S (camino S B H l) H i i)

def serieTrazas (S : Finset Linea) (B H : MatPaq) (L : ℕ) : Paquete :=
  unePaq (range L) (traza S B H)

def gradosTraza (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (x : (serieTrazas S B H L).indice) : ℕ × ℕ :=
  let l := x.1
  let i := x.2.1
  let j := x.2.2.1
  let c := leeCamino S β δ l i j x.2.2.2.1
  let r := δ j i x.2.2.2.2
  (longitud c + 1 + c.sitios.sum + r, ((range (longitud c + 1)).filter
    fun t => c.usaCampo t = true).card)

def ciclosTraza (S : Finset Linea) {B H : MatPaq} (β : TramosB B)
    (δ : GradosH H) (L : ℕ) : Serie2 :=
  porGrados (serieTrazas S B H L) (gradosTraza S β δ L)

theorem gradoCiclos (S : Finset Linea) {B H : MatPaq} (β : TramosB B)
    (δ : GradosH H) (L : ℕ) : ∀ a g, ciclosTraza S β δ L a g ≠ 0 → g ≤ a := by
  intro a g h
  by_contra! hlt
  apply h
  unfold ciclosTraza porGrados
  apply sum_eq_zero
  intro x hx
  obtain ⟨_, he⟩ := mem_filter.mp hx
  have hle : (gradosTraza S β δ L x).2 ≤ (gradosTraza S β δ L x).1 := by
    unfold gradosTraza
    exact (card_le_card (filter_subset _ _)).trans ((card_range _).le.trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  rw [he] at hle
  exact (Nat.not_le.mpr hlt hle).elim

end
end ReinasCorrespondencia
