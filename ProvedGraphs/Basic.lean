import Mathlib.Combinatorics.Digraph.Basic

def hello := "world"


structure NodeId (n : Nat) where
  val : USize
  isLt : val.toNat < n


instance (n : Nat) : DecidableEq (NodeId n) := by
  intro a b
  cases a with
  | mk va pa =>
  cases b with
  | mk vb pb =>
    by_cases h : va = vb
    · subst h
      exact isTrue (by simp)
    · exact isFalse (by
        intro h'
        cases h'
        exact h rfl)

structure GraphStore (V : Type) (n : Nat) where
  nodes : Array V
  adj   : Array (List (NodeId n))
  size_ok : nodes.size = n ∧ adj.size = n

def getAdj (G : GraphStore V n) (i : NodeId n) : List (NodeId n) :=
  G.adj.uget i.val (by
    have h := G.size_ok.right
    simpa [h] using i.isLt)

def toDigraph (G : GraphStore V n) : Digraph (NodeId n) :=
{ Adj := fun u v => v ∈ getAdj G u }

def edge (G : GraphStore V n) (u v : NodeId n) : Prop :=
  (toDigraph G).Adj u v

def reprEq (G₁ G₂ : GraphStore V n) : Prop :=
  toDigraph G₁ = toDigraph G₂

def representations (G : GraphStore V n) : Set (GraphStore V n) :=
  { G' | toDigraph G' = toDigraph G }


-- ds for bfs and dfs
def markVisited (vis : Array Bool) (i : NodeId n) (hsize : vis.size = n) : Array Bool :=
  vis.uset i.val true (by
    have := i.isLt
    simpa [hsize] using this)

def isVisited (vis : Array Bool) (i : NodeId n) (hsize : vis.size = n) : Bool :=
  vis.uget i.val (by
    have := i.isLt
    simpa [hsize] using this)

structure BFSState (n : Nat) where
  queue   : Std.Queue (NodeId n)
  visited : Array Bool
  visited_size : visited.size = n
  order   : List (NodeId n)
